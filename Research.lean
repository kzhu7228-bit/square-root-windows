import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Divisors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Filter Topology Finset
noncomputable section
namespace RootSums
open scoped Classical
inductive Rep : ℝ → Prop
  | zero : Rep 0
  | step {x : ℝ} (k : ℕ) (hk : 0 < k) (hx : Rep x) : Rep (x + Real.sqrt k)

theorem Rep.nn {x} (hx : Rep x) : 0 ≤ x := by
  induction hx with
  | zero => exact le_rfl
  | step k _ _ ih => exact add_nonneg ih (Real.sqrt_nonneg _)

theorem Rep.plus {x y} (hx : Rep x) (hy : Rep y) : Rep (x+y) := by
  induction hy with
  | zero => simpa using hx
  | step k hk _ ih => rw [← add_assoc]; exact Rep.step k hk ih

def pool : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => insert 0 ((pool n ×ˢ range ((n+1)^2+1)).image
      (fun p => p.1 + Real.sqrt p.2))

theorem inPool {x} (hx : Rep x) (n : ℕ) (h : x ≤ n) : x ∈ pool n := by
  induction hx generalizing n with
  | zero => cases n <;> simp [pool]
  | @step x k hk hx ih =>
    have one : (1:ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
      exact_mod_cast hk
    have nn := hx.nn
    cases n with
    | zero => simp only [Nat.cast_zero] at h; linarith
    | succ m =>
      rw [pool, mem_insert]
      right
      apply mem_image.mpr
      refine ⟨(x,k), mem_product.mpr ⟨ih m ?_, mem_range.mpr ?_⟩, rfl⟩
      · push_cast at h; linarith
      · apply Nat.lt_succ_of_le
        have hsq : (k:ℝ) ≤ ((↑(m+1 : ℕ)):ℝ)^2 := by
          rw [← Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
        exact_mod_cast hsq

def upto (n : ℕ) := (pool n).filter (fun x => Rep x ∧ x ≤ n)
def window (n : ℕ) (h : ℝ) := (upto (n+1)).filter (fun x : ℝ => n ≤ x ∧ x < n+h)

@[simp] theorem memU {n : ℕ} {x : ℝ} : x ∈ upto n ↔ Rep x ∧ x ≤ n := by
  rw [upto,mem_filter]
  exact ⟨And.right,fun h => ⟨inPool h.1 n h.2,h⟩⟩

theorem hit (n s x y h : ℝ) (target : x = n + h / 2 - s) (err : |y-x| < h/2) :
    n < s+y ∧ s+y < n+h := by
  obtain ⟨lo, hi⟩ := abs_lt.mp err
  constructor <;> linarith

def Cover (n m : ℕ) (h : ℝ) (T : Finset ℝ) :=
  ∀ x : ℝ, (n:ℝ) - m ≤ x → x ≤ n + h/2 → ∃ y ∈ T, Rep y ∧ |y-x| < h/2

theorem count {n m : ℕ} {h : ℝ} {T : Finset ℝ} (hp : 0 < h) (hs : h ≤ 1)
    (hc : Cover n m h T) : (upto m).card ≤ (window n h).card * T.card := by
  have pick : ∀ s ∈ upto m, ∃ y ∈ T, s+y ∈ window n h := by
    intro s hs'
    obtain ⟨hr,hm⟩ := memU.mp hs'
    obtain ⟨y,hy,ry,err⟩ := hc (n+h/2-s) (by linarith) (by linarith [hr.nn])
    obtain ⟨a,b⟩ := hit n s _ y h rfl err
    exact ⟨y,hy,mem_filter.mpr ⟨memU.mpr ⟨hr.plus ry,by push_cast; linarith⟩,a.le,b⟩⟩
  let f (s : ℝ) := if p : s ∈ upto m then (pick s p).choose else 0
  rw [← card_product]
  apply card_le_card_of_injOn (fun s => (s+f s, f s))
  · intro s hs'
    have a : s ∈ upto m := hs'
    simp only [mem_coe, mem_product, f, dite_eq_left a]
    exact ⟨(pick s a).choose_spec.2,(pick s a).choose_spec.1⟩
  · intro a _ b _ he
    change (a+f a,f a) = (b+f b,f b) at he
    obtain ⟨p,q⟩ := Prod.mk.inj he
    linarith

def width (n : ℕ) := Real.exp (-(Real.log n)^2)
def scale (n : ℕ) := (n : ℝ) ^ (2/3 : ℝ)
def mass (n : ℕ) := Real.log (upto n).card
def localMass (n : ℕ) := Real.log (window n (width n)).card

theorem width_le (n) : width n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem exactWindow {n : ℕ} {x : ℝ} :
    x ∈ window n (width n) ↔ Rep x ∧ n ≤ x ∧ x < n + width n := by
  rw [window,mem_filter,memU]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by push_cast; linarith [h.2.2,width_le n]⟩,h.2⟩⟩

theorem bounds {n m : ℕ} {T : Finset ℝ} (hc : Cover n m (width n) T) :
    mass m - Real.log T.card ≤ localMass n ∧ localMass n ≤ mass (n+1) := by
  have pos : 0 < (upto m).card := card_pos.mpr ⟨0,memU.mpr ⟨Rep.zero,by positivity⟩⟩
  have hk := count (show 0 < width n from Real.exp_pos _) (width_le n) hc
  have pp := Nat.pos_of_ne_zero (ne_of_gt (pos.trans_le hk))
  have pw : 0 < (window n (width n)).card := Nat.pos_of_ne_zero fun e => by simp [e] at pp
  have pt : 0 < T.card := Nat.pos_of_ne_zero fun e => by simp [e] at pp
  constructor
  · have l := Real.log_le_log (Nat.cast_pos.mpr pos : (0:ℝ) < (upto m).card)
        (Nat.cast_le.mpr hk)
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at l
    exact sub_le_iff_le_add.mpr l
  · exact Real.log_le_log (Nat.cast_pos.mpr pw) (Nat.cast_le.mpr (card_filter_le _ _))

theorem transfer (C : ℝ) (m : ℕ → ℕ) (T : ℕ → Finset ℝ)
    (hc : ∀ᶠ n in atTop, Cover n (m n) (width n) (T n))
    (hl : Tendsto (fun n => mass (m n) / scale n) atTop (𝓝 C))
    (hu : Tendsto (fun n => mass (n+1) / scale n) atTop (𝓝 C))
    (ht : Tendsto (fun n => Real.log (T n).card / scale n) atTop (𝓝 0)) :
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) := by
  have lower := hl.sub ht
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower hu
  · filter_upwards [hc] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (bounds hn).1 (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [hc] with n hn
    exact div_le_div_of_nonneg_right (bounds hn).2 (Real.rpow_nonneg (by positivity) _)

theorem shifted {C : ℝ} (base : Tendsto (fun n => mass n / scale n) atTop (𝓝 C))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n => mass (m n) / scale n) atTop (𝓝 C) := by
  have ht := hr.rpow_const (p := (2/3 : ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at ht
  have h := (base.comp hm).mul ht
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < m n at hn
  have hp : scale (m n) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  simp only [Function.comp_apply, Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  change mass (m n) / scale (m n) * (scale (m n) / scale n) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp]

theorem upperRatio :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  push_cast
  rw [add_div, div_self hn', one_div]
  rfl

theorem loss {T : ℕ → Finset ℝ} {D : ℕ → ℕ}
    (small : ∀ᶠ n in atTop, (D n : ℝ) ≤ 8 * (Real.log n)^2 ∧
      (T n).card ≤ (n+2)^(D n)) :
    Tendsto (fun n => Real.log (T n).card / scale n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) (show (0:ℝ) < 2/3 by norm_num)
    ).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.const_mul 16
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards with n
    apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases e : (T n).card = 0
    · simp [e]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)
  · filter_upwards [small,eventually_ge_atTop 2] with n hn h2
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast h2
    simp only [Function.comp_apply, Real.rpow_natCast, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have l := Real.log_nonneg (show (1:ℝ) ≤ n by linarith)
    by_cases e : (T n).card = 0
    · rw [e,Nat.cast_zero,Real.log_zero]; positivity
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e) :
      (0:ℝ) < (T n).card) (Nat.cast_le.mpr hn.2)
    rw [Nat.cast_pow,Real.log_pow] at h1
    have h3 := Real.log_le_log (show (0:ℝ) < ↑(n+2 : ℕ) by positivity)
      (show (↑(n+2 : ℕ):ℝ) ≤ (n:ℝ)^2 by push_cast; nlinarith)
    rw [Real.log_pow] at h3
    push_cast at h3 h1
    calc
      _ ≤ _ := h1
      _ ≤ (D n:ℝ) * (2 * Real.log n) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ ≤ 8 * (Real.log n)^2 * (2 * Real.log n) := mul_le_mul_of_nonneg_right hn.1 (by positivity)
      _ ≤ _ := by ring_nf; exact le_rfl

theorem mainReduction (C : ℝ) (m D : ℕ → ℕ) (T : ℕ → Finset ℝ)
    (base : Tendsto (fun n => mass n / scale n) atTop (𝓝 C))
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1))
    (hc : ∀ᶠ n in atTop, Cover n (m n) (width n) (T n))
    (small : ∀ᶠ n in atTop, (D n : ℝ) ≤ 8 * (Real.log n)^2 ∧
      (T n).card ≤ (n+2)^(D n)) :
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) :=
  transfer C m T hc (shifted base hm hr)
    (shifted base (tendsto_add_atTop_nat 1) upperRatio) (loss small)

def rnd (a : ℝ) : ℤ := ⌊a+1/2⌋

theorem rounding {d : ℕ} (a u : Fin d → ℝ) (B : ℝ)
    (ha : ∀ j, |a j| ≤ B) :
    |(∑ j, a j * (rnd (u j) : ℝ)) - ∑ j, a j * u j| ≤ d * B / 2 := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin d, B / 2 := by
      apply sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      have h : |(rnd (u j) : ℝ) - u j| ≤ 1/2 := by
        unfold rnd
        rw [abs_le]
        constructor <;> linarith [Int.floor_le (u j+1/2),Int.lt_floor_add_one (u j+1/2)]
      exact (mul_le_mul (ha j) h (abs_nonneg _) ((abs_nonneg _).trans (ha j))).trans
        (by rw [← mul_div_assoc,mul_one])
    _ = _ := by simp [mul_div_assoc]

#print axioms mainReduction
#print axioms rounding

variable {d : ℕ}

def adjustments (n : ℕ) (w : Fin d → ℝ) : Finset ℝ :=
  univ.image (fun z : Fin d → Fin (n+2) => ∑ i, w i * (z i : ℕ))

theorem sizeAdj (n : ℕ) (w : Fin d → ℝ) :
    (adjustments n w).card ≤ (n+2)^d := by
  apply card_image_le.trans
  simp

theorem repSum (w : Fin d → ℝ) (hw : ∀ i, Rep (w i)) (z : Fin d → ℕ) :
    Rep (∑ i, w i * (z i : ℝ)) := by
  have single (i : Fin d) (k : ℕ) : Rep (w i * (k:ℝ)) := by
    induction k with
    | zero => simpa using Rep.zero
    | succ k ih => rw [Nat.cast_succ,mul_add,mul_one]; exact ih.plus (hw i)
  suffices ∀ s : Finset (Fin d), Rep (∑ i ∈ s, w i * (z i : ℝ)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Rep.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (single i _).plus ih

theorem dotSwap (w : Fin d → ℝ) (M : Fin d → Fin d → ℤ) (v : Fin d → ℝ) :
    (∑ i, w i * ∑ j, (M i j:ℝ) * v j) =
      ∑ j, (∑ i, w i * (M i j:ℝ)) * v j := by
  simp only [mul_sum, sum_mul,mul_assoc]
  rw [sum_comm]

theorem matrixCover {n m : ℕ} (w : Fin d → ℝ) (M : Fin d → Fin d → ℤ)
    (P B : ℝ) (hw : ∀ i, Rep (w i)) (hw1 : ∀ i, 1 ≤ w i)
    (entry : ∀ i j, |(M i j:ℝ)| ≤ P)
    (col : ∀ j, |∑ i, w i * (M i j:ℝ)| ≤ B)
    (mesh : d * B < width n)
    (solve : ∀ x : ℝ, (n:ℝ)-m ≤ x → ∃ u : Fin d → ℝ,
      (∀ i, d * P / 2 ≤ ∑ j, (M i j:ℝ) * u j) ∧
      (∑ i, w i * ∑ j, (M i j:ℝ) * u j) = x) :
    Cover n m (width n) (adjustments n w) := by
  intro x lo hi
  obtain ⟨u,hu,hx⟩ := solve x lo
  let z (i : Fin d) : ℤ := ∑ j, M i j * rnd (u j)
  have castz (i) : (z i:ℝ) = ∑ j, (M i j:ℝ) * (rnd (u j):ℝ) := by
    simp [z]
  have zn (i) : 0 ≤ z i := by
    have h := (abs_sub_le_iff.mp (rounding (fun j => (M i j:ℝ)) u P (entry i))).2
    have v : (0:ℝ) ≤ (z i:ℝ) := by rw [castz]; linarith [hu i]
    exact_mod_cast v
  let y := ∑ i, w i * (z i:ℝ)
  have err : |y-x| < width n / 2 := by
    unfold y
    simp_rw [castz]
    rw [← hx,dotSwap,dotSwap]
    exact (rounding _ u B col).trans_lt (by linarith)
  have yl : y < (n:ℝ)+2 := by linarith [(abs_lt.mp err).2,width_le n]
  have zlt (i) : (z i).toNat < n+2 := by
    have le : w i * (z i:ℝ) ≤ y := by
      apply single_le_sum (f := fun k => w k * (z k:ℝ)) _ (mem_univ i)
      intro k _
      exact mul_nonneg (by linarith [hw1 k]) (by exact_mod_cast zn k)
    have zz := le_mul_of_one_le_left (show (0:ℝ) ≤ z i by exact_mod_cast zn i) (hw1 i)
    have lt : (z i:ℝ) < (↑(n+2 : ℕ):ℝ) := by push_cast; linarith
    have lt' : z i < (↑(n+2 : ℕ):ℤ) := by exact_mod_cast lt
    omega
  have yz : y = ∑ i, w i * ((z i).toNat:ℝ) := by
    apply sum_congr rfl
    intro i _
    have eq : ((z i).toNat:ℝ) = (z i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (zn i)
    rw [eq]
  refine ⟨y,?_,yz.symm ▸ repSum w hw (fun i => (z i).toNat),err⟩
  exact mem_image.mpr ⟨fun i => ⟨(z i).toNat,zlt i⟩,mem_univ _,yz.symm⟩

#print axioms matrixCover

structure Data (n m d : ℕ) where
  w : Fin d → ℝ
  M : Fin d → Fin d → ℤ
  P : ℝ
  B : ℝ
  rep : ∀ i, Rep (w i)
  unit : ∀ i, 1 ≤ w i
  total : 0 < ∑ i, w i
  entry : ∀ i j, |(M i j:ℝ)| ≤ P
  col : ∀ j, |∑ i, w i * (M i j:ℝ)| ≤ B
  mesh : d * B < width n
  reserve : d * P / 2 * (∑ i, w i) ≤ (n:ℝ)-m
  onto : Function.Surjective (fun u : Fin d → ℝ => fun i => ∑ j, (M i j:ℝ) * u j)

theorem Data.cover {n m : ℕ} (a : Data n m d) :
    Cover n m (width n) (adjustments n a.w) := by
  apply matrixCover a.w a.M a.P a.B a.rep a.unit a.entry a.col a.mesh
  intro x hx
  obtain ⟨u,hu⟩ := a.onto (fun _ => x / ∑ i, a.w i)
  have eq (i) : (∑ j, (a.M i j:ℝ) * u j) = x / ∑ k, a.w k := congrFun hu i
  refine ⟨u,?_,?_⟩
  · intro i
    rw [eq]
    exact (le_div_iff₀ a.total).mpr (a.reserve.trans hx)
  · simp_rw [eq]
    rw [← sum_mul, mul_div_cancel₀ _ a.total.ne']

theorem shortInterval (C : ℝ) (m D : ℕ → ℕ)
    (base : Tendsto (fun n => mass n / scale n) atTop (𝓝 C))
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1))
    (small : ∀ᶠ n in atTop, (D n : ℝ) ≤ 8 * (Real.log n)^2)
    (existsData : ∀ᶠ n in atTop, Nonempty (Data n (m n) (D n))) :
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) := by
  let T (n : ℕ) := if h : Nonempty (Data n (m n) (D n)) then
      adjustments n (Classical.choice h).w else ∅
  apply mainReduction C m D T base hm hr
  · filter_upwards [existsData] with n h
    simp only [T,dite_eq_left h]
    exact (Classical.choice h).cover
  · filter_upwards [small,existsData] with n hs h
    refine ⟨hs,?_⟩
    simp only [T,dite_eq_left h]
    exact sizeAdj _ _

#print axioms shortInterval


def subs (w : Fin d → ℝ) (s : Finset (Fin d)) := ∑ i ∈ s, w i

theorem gap (w : Fin d → ℝ) (hw : ∀ i, 1 ≤ w i)
    (unique : Function.Injective (subs w)) (t : ℝ) (ht : 0 < t)
    (budget : (∑ i, w i) < (↑(2^d-1 : ℕ) : ℝ) * t) :
    ∃ s u, 0 < subs w s - subs w u ∧ subs w s - subs w u < t := by
  have nn (s) : 0 ≤ subs w s :=
    sum_nonneg fun i _ => by linarith [hw i]
  have bound (s) : ⌊subs w s / t⌋₊ < 2^d-1 := by
    rw [Nat.floor_lt (div_nonneg (nn s) ht.le),div_lt_iff₀ ht]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => by linarith [hw i])) budget
  let f (s : Finset (Fin d)) : Fin (2^d-1) := ⟨_,bound s⟩
  have cards : Fintype.card (Fin (2^d-1)) < Fintype.card (Finset (Fin d)) := by
    rw [Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
    exact Nat.sub_lt (by positivity) (by decide)
  obtain ⟨s,u,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f cards
  have near (a b) (e : f a = f b) : subs w a - subs w b < t := by
    have eq : ⌊subs w a / t⌋₊ = ⌊subs w b / t⌋₊ := congrArg Fin.val e
    have h := Nat.lt_floor_add_one (subs w a / t)
    rw [eq] at h
    have le := Nat.floor_le (div_nonneg (nn b) ht.le)
    have lt : (subs w a - subs w b) / t < 1 := by rw [sub_div]; linarith
    simpa using (div_lt_iff₀ ht).mp lt
  rcases lt_or_gt_of_ne (unique.ne ne) with h|h
  · exact ⟨u,s,sub_pos.mpr h,near u s he.symm⟩
  · exact ⟨s,u,sub_pos.mpr h,near s u he⟩

#print axioms gap



theorem subsUnique {w : Fin d → ℝ} (li : LinearIndependent ℚ w) :
    Function.Injective (subs w) := by
  intro s t he
  let v (s : Finset (Fin d)) (i : Fin d) : ℚ := if i ∈ s then 1 else 0
  have eq (s) : (∑ i, v s i • w i) = subs w s := by
    simp [v,ite_smul,sum_ite_mem,subs]
  have h := Fintype.linearIndependent_iffₛ.mp li (v s) (v t)
    ((eq s).trans (he.trans (eq t).symm))
  ext i
  specialize h i
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp_all [v]

theorem invertible {w : Fin d → ℝ} (li : LinearIndependent ℚ w)
    (M : Fin d → Fin d → ℤ) (e : ℝ) (ne : e ≠ 0)
    (col : ∀ j, (∑ i, w i * (M i j:ℝ)) = e * w j) :
    Function.Surjective (fun v : Fin d → ℝ => fun i => ∑ j, (M i j:ℝ) * v j) := by
  let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of (fun i j => (M i j:ℚ))
  have eval (v : Fin d → ℚ) :
      (∑ i, w i * ((A.mulVec v i : ℚ):ℝ)) = e * ∑ i, v i • w i := by
    simp only [A,Matrix.mulVec,dotProduct,Matrix.of_apply,Rat.cast_sum,Rat.cast_mul,
      Rat.cast_intCast]
    rw [dotSwap,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [col,Rat.smul_def]
    ring
  have inj : Function.Injective A.mulVec := by
    intro v u h
    have hh := eval v
    rw [h,eval] at hh
    exact funext (Fintype.linearIndependent_iffₛ.mp li v u (mul_left_cancel₀ ne hh.symm))
  have unit := Matrix.mulVec_injective_iff_isUnit.mp inj
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (unit.map (Rat.castHom ℝ).mapMatrix)
  intro y
  obtain ⟨v,hv⟩ := surj y
  refine ⟨v,funext fun i => ?_⟩
  simpa [A,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply] using congrFun hv i

/-- Columns encode multiplication by the sum of the basis elements in s. -/
structure BasisData (n m d : ℕ) where
  w : Fin d → ℝ
  A : Finset (Fin d) → Fin d → Fin d → ℤ
  P : ℝ
  R : ℝ
  t : ℝ
  tp : 0 < t
  rep : ∀ i, Rep (w i)
  unit : ∀ i, 1 ≤ w i
  top : ∀ i, w i ≤ R
  total : 0 < ∑ i, w i
  li : LinearIndependent ℚ w
  budget : (∑ i, w i) < (↑(2^d-1 : ℕ) : ℝ) * t
  mesh : d * (t * R) < width n
  reserve : d * P / 2 * (∑ i, w i) ≤ (n:ℝ)-m
  entries : ∀ s i j, 0 ≤ (A s i j:ℝ) ∧ (A s i j:ℝ) ≤ P
  mult : ∀ s j, (∑ i, w i * (A s i j:ℝ)) = subs w s * w j

theorem construct {n m : ℕ} (a : BasisData n m d) : Nonempty (Data n m d) := by
  obtain ⟨s,u,p,q⟩ := gap a.w a.unit (subsUnique a.li) a.t a.tp a.budget
  refine ⟨⟨a.w,fun i j => a.A s i j - a.A u i j,a.P,a.t*a.R,a.rep,a.unit,a.total,
    ?_,?_,a.mesh,a.reserve,?_⟩⟩
  · intro i j
    rw [Int.cast_sub,abs_le]
    constructor <;> linarith [(a.entries s i j).1,(a.entries s i j).2,
      (a.entries u i j).1,(a.entries u i j).2]
  · intro j
    simp only [Int.cast_sub,mul_sub,sum_sub_distrib,a.mult,← sub_mul]
    have nn : 0 ≤ a.w j := by linarith [a.unit j]
    rw [abs_of_nonneg (mul_nonneg p.le nn)]
    exact mul_le_mul q.le (a.top j) nn a.tp.le

  · apply invertible a.li _ _ p.ne'
    intro j
    simp only [Int.cast_sub,mul_sub,sum_sub_distrib,a.mult,sub_mul]

theorem fromBasis (C : ℝ) (m D : ℕ → ℕ)
    (base : Tendsto (fun n => mass n / scale n) atTop (𝓝 C))
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1))
    (small : ∀ᶠ n in atTop, (D n : ℝ) ≤ 8 * (Real.log n)^2)
    (hb : ∀ᶠ n in atTop, Nonempty (BasisData n (m n) (D n))) :
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) := by
  apply shortInterval C m D base hm hr small
  filter_upwards [hb] with n hn
  exact construct (Classical.choice hn)

#print axioms fromBasis
end RootSums


namespace Radicals
abbrev K := algebraicClosure ℚ ℂ
abbrev G := K ≃ₐ[ℚ] K

theorem csq (n : ℕ) : (Real.sqrt n : ℂ)^2 = n := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

def root (n : ℕ) : K :=
  ⟨Real.sqrt n, mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n:=2) (by decide) (by
    rw [csq]
    simpa using (isAlgebraic_algebraMap (A:=ℂ) (n:ℚ))))⟩

theorem rsq (n : ℕ) : root n ^ 2 = (n:K) := by
  apply Subtype.ext
  simpa [root] using csq n

theorem rn {n : ℕ} (hn : Squarefree n) : root n ≠ 0 := by
  intro h
  have e := rsq n
  rw [h,zero_pow (by decide : 2 ≠ 0)] at e
  exact hn.ne_zero (by exact_mod_cast e.symm)

theorem sign (g : G) (n : ℕ) : g (root n) = root n ∨ g (root n) = -root n := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, rsq, map_natCast]

def chi (n : ℕ) (hn : Squarefree n) : G →* K where
  toFun g := g (root n) / root n
  map_one' := div_self (rn hn)
  map_mul' g h := by
    rw [AlgEquiv.mul_apply]
    rcases sign h n with a | a
    · rw [a,div_self (rn hn),mul_one]
    · rw [a,map_neg,neg_div,neg_div,div_self (rn hn),mul_neg_one]

theorem distinct {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (h : chi m hm = chi n hn) : m = n := by
  have fix : ∀ g : G, g (root m * root n) = root m * root n := by
    intro g
    have e : g (root m) / root m = g (root n) / root n := DFunLike.congr_fun h g
    rw [map_mul]
    rcases sign g m with a|a
    · rw [a,div_self (rn hm)] at e
      rw [a,(div_eq_one_iff_eq (rn hn)).mp e.symm]
    · rw [a,neg_div,div_self (rn hm)] at e
      have b := (div_eq_iff (rn hn)).mp e.symm
      rw [a,b,neg_one_mul,neg_mul_neg]
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) _).mpr fix
  have sq : IsSquare (m*n) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨q,?_⟩
    apply (algebraMap ℚ K).injective
    rw [map_mul,hq,← sq,mul_pow,rsq,rsq,map_natCast,Nat.cast_mul]
  exact Nat.dvd_antisymm (hm.dvd_of_isSquare_mul sq)
    (hn.dvd_of_isSquare_mul (mul_comm m n ▸ sq))

theorem independent {ι : Type} [Fintype ι] (a : ι → ℕ) (inj : Function.Injective a)
    (sf : ∀ i, Squarefree (a i)) : LinearIndependent ℚ (fun i => Real.sqrt (a i)) := by
  let c (i : ι) := chi (a i) (sf i)
  have ci : Function.Injective c := fun i j e => inj (distinct (sf i) (sf j) e)
  have li := (linearIndependent_monoidHom G K).comp c ci
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  have eq : (∑ i, (v i : K) * root (a i)) = 0 := by
    apply Subtype.ext
    have z := congrArg Complex.ofReal hv
    simp only [Rat.smul_def, Complex.ofReal_sum, Complex.ofReal_mul,Complex.ofReal_ratCast,
      Complex.ofReal_zero] at z
    simpa [root] using z
  have rel : (∑ i, ((v i : K) * root (a i)) • (c i : G → K)) = 0 := by
    funext g
    have z := congrArg g eq
    simp only [map_sum,map_mul,map_ratCast,map_zero] at z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul, Pi.zero_apply]
    refine (sum_congr rfl (fun i _ => ?_)).trans z
    change (v i : K) * root (a i) * (g (root (a i)) / root (a i)) = _
    rw [mul_assoc,mul_div_cancel₀ _ (rn (sf i))]
  intro i
  have u := Fintype.linearIndependent_iff.mp li (fun j => (v j : K) * root (a j)) rel i
  exact_mod_cast (mul_eq_zero.mp u).resolve_right (rn (sf i))

#print axioms independent
end Radicals

namespace RootSums
variable {d P : ℕ}

theorem productIndex (e : Fin d ≃ ↥(P.divisors)) (i j : Fin d) :
    ∃ k : Fin d, ∃ b : ℕ, b ≤ P ∧
      Real.sqrt (e i).val * Real.sqrt (e j).val = Real.sqrt (e k).val * b := by
  have h (a : Fin d) := Nat.mem_divisors.mp (e a).property
  have pp := Nat.pos_of_ne_zero (h i).2
  have pos (a : Fin d) := Nat.pos_of_dvd_of_pos (h a).1 pp
  obtain ⟨a,b,ha,_,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos (pos i) (pos j))
  have div : a ∣ P := by
    apply (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [sq]
    apply dvd_trans _ (mul_dvd_mul (h i).1 (h j).1)
    rw [← eq]
    exact dvd_mul_left _ _
  let v : ↥(P.divisors) := ⟨a,Nat.mem_divisors.mpr ⟨div,pp.ne'⟩⟩
  refine ⟨e.symm v,b,?_,?_⟩
  · have le : b^2 ≤ P^2 := calc
      _ ≤ b^2*a := Nat.le_mul_of_pos_right _ ha
      _ = _ := eq
      _ ≤ P^2 := by rw [sq]; exact Nat.mul_le_mul (Nat.le_of_dvd pp (h i).1) (Nat.le_of_dvd pp (h j).1)
    nlinarith
  · rw [Equiv.apply_symm_apply,← Real.sqrt_mul (Nat.cast_nonneg _),← Nat.cast_mul,← eq]
    simp only [v,Nat.cast_mul,Nat.cast_pow]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),mul_comm]

theorem tableExists (e : Fin d ≃ ↥(P.divisors)) :
    ∃ A : Finset (Fin d) → Fin d → Fin d → ℤ,
      (∀ s i j, 0 ≤ (A s i j : ℝ) ∧ (A s i j : ℝ) ≤ (d:ℝ)*P) ∧
      ∀ s j, (∑ i, Real.sqrt (e i).val * (A s i j:ℝ)) =
        subs (fun i => Real.sqrt (e i).val) s * Real.sqrt (e j).val := by
  choose k b hb he using productIndex e
  let a (u i j : Fin d) : ℤ := if i = k u j then ↑(b u j) else 0
  refine ⟨fun s i j => ∑ u ∈ s, a u i j,?_,?_⟩
  · intro s i j
    rw [Int.cast_sum]
    constructor
    · apply sum_nonneg
      intro u _
      unfold a
      split <;> simp
    · calc
        _ ≤ ∑ _u ∈ s, (P:ℝ) := by
          apply sum_le_sum
          intro u _
          unfold a
          split
          · exact_mod_cast hb u j
          · simp
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast (show s.card ≤ d by simpa using card_le_univ s)
  · intro s j
    unfold subs
    simp only [Int.cast_sum, mul_sum]
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [he u j]
    simp [a,mul_ite]

#print axioms tableExists


theorem divisorBasis {n m : ℕ} (sf : Squarefree P) (card : P.divisors.card = d)
    (budget : 2 * ((d:ℝ)*P)^2 < (↑(2^d-1 : ℕ) : ℝ) * width n)
    (reserve : ((d:ℝ)*P)^3 ≤ (n:ℝ)-m) : Nonempty (BasisData n m d) := by
  let e : Fin d ≃ ↥(P.divisors) := (Fintype.equivFinOfCardEq (by simpa using card :
    Fintype.card ↥(P.divisors) = d)).symm
  let a (i : Fin d) := (e i).val
  let w (i : Fin d) := Real.sqrt (a i)
  have pp := Nat.pos_of_ne_zero sf.ne_zero
  have div (i) : a i ∣ P := (Nat.mem_divisors.mp (e i).property).1
  have pos (i) := Nat.pos_of_dvd_of_pos (div i) pp
  have dp : 0 < d := by
    rw [← card]
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,pp.ne'⟩⟩
  have unit (i) : 1 ≤ w i := by
    unfold w
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast pos i
  have top (i) : w i ≤ P := by
    have l : (a i:ℝ) ≤ P := by exact_mod_cast Nat.le_of_dvd pp (div i)
    have one : (1:ℝ) ≤ P := by exact_mod_cast pp
    have sqw : w i ^ 2 = (a i:ℝ) := Real.sq_sqrt (by positivity)
    nlinarith
  have total : (∑ i, w i) ≤ (d:ℝ)*P := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => top i))
  have wp : 0 < (∑ i, w i) :=
    sum_pos (fun i _ => by linarith [unit i]) ⟨⟨0,dp⟩,mem_univ _⟩
  have hdp : 0 < (d:ℝ)*P := by positivity
  have hw : 0 < width n := Real.exp_pos _
  obtain ⟨A,hA,hM⟩ := tableExists e
  refine ⟨⟨w,A,(d:ℝ)*P,P,width n / (2 * ((d:ℝ)*P)),by positivity,?_,unit,top,wp,
    Radicals.independent a (fun _ _ h => e.injective (Subtype.ext h))
      (fun i => Squarefree.squarefree_of_dvd (div i) sf),?_,?_,?_,hA,hM⟩⟩
  · intro i
    simpa [w] using Rep.step (a i) (pos i) Rep.zero
  · apply lt_of_le_of_lt total
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith
  · have eq : (d:ℝ) * (width n / (2 * ((d:ℝ)*P)) * P) = width n / 2 := by
      field_simp
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_left total (by positivity))
    have one : (1:ℝ) ≤ P := by exact_mod_cast pp
    have h : (d:ℝ) ≤ (d:ℝ)*P := le_mul_of_one_le_right (by positivity) one
    apply le_trans _ reserve
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ((d:ℝ)*P)),pow_nonneg hdp.le 3]

#print axioms divisorBasis

theorem primes (r : ℕ) : ∃ P : ℕ, Squarefree P ∧ P.divisors.card = 2^r ∧
    P ≤ 2^(r*r) ∧ ∀ q : ℕ, q.Prime → q ∣ P → q ≤ 2^r := by
  induction r with
  | zero =>
    refine ⟨1,squarefree_one,by simp,by simp,?_⟩
    intro q hq hd
    exact Nat.le_of_dvd (by decide) hd
  | succ r ih =>
    obtain ⟨P,sf,hc,hp,bd⟩ := ih
    obtain ⟨p,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^r) (by positivity)
    have co : p.Coprime P := pr.coprime_iff_not_dvd.mpr (fun dv => lo.not_ge (bd p pr dv))
    refine ⟨p*P,squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp co,pr.squarefree,sf⟩,?_,?_,?_⟩
    · rw [co.card_divisors_mul,pr.divisors,hc,pow_succ']
      simp [Ne.symm pr.ne_one]
    · apply (Nat.mul_le_mul hi hp).trans
      rw [← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    · intro q hq hd
      rw [pow_succ']
      rcases hq.dvd_mul.mp hd with dv|dv
      · rw [(Nat.prime_dvd_prime_iff_eq hq pr).mp dv]
        exact hi
      · exact (bd q hq dv).trans (by omega)

def cap (r : ℕ) : ℕ := 2^r * 2^(r*r)

theorem numericBasis {n m r : ℕ}
    (budget : 2 * (cap r : ℝ)^2 < (↑(2^(2^r)-1 : ℕ) : ℝ) * width n)
    (reserve : (cap r : ℝ)^3 ≤ (n:ℝ)-m) :
    Nonempty (BasisData n m (2^r)) := by
  obtain ⟨P,sf,hc,hp,_⟩ := primes r
  have le : (↑(2^r : ℕ):ℝ)*P ≤ cap r := by
    exact_mod_cast Nat.mul_le_mul_left (2^r) hp
  apply divisorBasis sf hc
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) le 2) (by norm_num)) budget
  · exact le_trans (pow_le_pow_left₀ (by positivity) le 3) reserve

#print axioms numericBasis

theorem ltwo : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  · linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem capBound {n r : ℕ} (np : 0 < n) (l : 4 ≤ Real.log n)
    (ll : 1 ≤ Real.log (Real.log n))
    (lim : 660 * Real.log (Real.log n)^2 ≤ Real.log n)
    (high : (2:ℝ)^r ≤ 8 * Real.log n ^ 2) :
    (cap r : ℝ)^3 ≤ Real.sqrt n := by
  have lp : 0 < Real.log n := by linarith
  have h := Real.log_le_log (by positivity) high
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
      show (8:ℝ) = 2^3 by norm_num,Real.log_pow] at h
  push_cast at h
  have hr : (r:ℝ) ≤ 10 * Real.log (Real.log n) := by
    nlinarith [ltwo.1,ltwo.2,mul_le_mul_of_nonneg_left ltwo.1 (Nat.cast_nonneg r)]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  have cp : (0:ℝ) < cap r := by unfold cap; positivity
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt (by positivity),Real.log_pow,cap,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have h1 := mul_le_mul_of_nonneg_left ltwo.2 (Nat.cast_nonneg (α:=ℝ) r)
  have h2 := mul_le_mul_of_nonneg_left ltwo.2 (show (0:ℝ) ≤ (r:ℝ)*r by positivity)
  nlinarith [sq_nonneg (Real.log (Real.log n)-1)]

theorem enough {n r : ℕ} (np : 0 < n) (l : 4 ≤ Real.log n)
    (low : 4 * Real.log n ^ 2 ≤ (2:ℝ)^r)
    (cp : (cap r : ℝ)^3 ≤ Real.sqrt n) :
    2 * (cap r : ℝ)^2 < (↑(2^(2^r)-1 : ℕ) : ℝ) * width n := by
  have a : 1 ≤ (cap r:ℝ) := by exact_mod_cast (show 0 < cap r by unfold cap; positivity)
  have sn : Real.sqrt n ≤ n := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast np
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have b : (cap r:ℝ)^2 ≤ n :=
    (show (cap r:ℝ)^2 ≤ (cap r:ℝ)^3 by nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg (cap r:ℝ))]).trans (cp.trans sn)
  have large : 4 * (n:ℝ) < (2:ℝ)^(2^r : ℕ) * width n := by
    unfold width
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_pow,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ltwo.1 (show 0 ≤ (2:ℝ)^r by positivity),ltwo.2]
  have k : 2 ≤ 2^(2^r : ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ (2^r : ℕ) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have kk : (2:ℝ)^(2^r : ℕ) ≤ 2 * (↑(2^(2^r)-1 : ℕ) : ℝ) := by
    exact_mod_cast (show (2^(2^r) : ℕ) ≤ 2 * (2^(2^r)-1) by omega)
  linarith [mul_le_mul_of_nonneg_right kk (show 0 ≤ width n from (Real.exp_pos _).le)]

theorem parameters : ∃ r : ℕ → ℕ, ∀ᶠ n in atTop,
    (2:ℝ)^(r n) ≤ 8 * Real.log n ^ 2 ∧
    (cap (r n):ℝ)^3 ≤ Real.sqrt n ∧
    2 * (cap (r n):ℝ)^2 < (↑(2^(2^(r n))-1 : ℕ) : ℝ) * width n := by
  have pick (x : ℝ) : ∃ k : ℕ, 4 ≤ x → 4*x^2 ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 8*x^2 := by
    by_cases h : 4 ≤ x
    · obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ 4*x^2 by nlinarith)
        (show (1:ℝ) < 2 by norm_num)
      exact ⟨k+1,fun _ => ⟨hi.le, by rw [pow_succ]; linarith⟩⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose f hf using pick
  refine ⟨fun n => f (Real.log n),?_⟩
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ll := Real.tendsto_log_atTop.comp l
  have sm := (isLittleO_log_rpow_rpow_atTop (↑(2:ℕ)) (show (0:ℝ) < 1 by norm_num)
    ).tendsto_div_nhds_zero.comp l
  filter_upwards [eventually_gt_atTop 0,l.eventually (eventually_ge_atTop 4),
    ll.eventually (eventually_ge_atTop 1),sm.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/660 by norm_num))] with n np a b c
  simp only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one] at a b c
  have v := (div_lt_iff₀ (show 0 < Real.log n by linarith)).mp c
  obtain ⟨low,high⟩ := hf _ a
  have cp := capBound np a b (by linarith) high
  exact ⟨high,cp,enough np a low cp⟩

theorem reduction (C : ℝ)
    (base : Tendsto (fun n => mass n / scale n) atTop (𝓝 C)) :
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) := by
  obtain ⟨r,h⟩ := parameters
  let m (n : ℕ) := n - cap (r n)^3
  have sub : ∀ᶠ n in atTop, (m n:ℝ) = (n:ℝ) - (cap (r n):ℝ)^3 := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn np
    have sn : Real.sqrt n ≤ n := by
      have one : (1:ℝ) ≤ n := by exact_mod_cast np
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    have le : cap (r n)^3 ≤ n := by exact_mod_cast hn.2.1.trans sn
    unfold m
    rw [Nat.cast_sub le,Nat.cast_pow]
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ratio : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 1) := by
    have lo := (tendsto_const_nhds (x:=(1:ℝ))).sub
      (Real.tendsto_sqrt_atTop.comp nt).inv_tendsto_atTop
    rw [sub_zero] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [h,sub,eventually_gt_atTop 0] with n hn eq np
      have nz : (n:ℝ) ≠ 0 := by positivity
      change 1 - (Real.sqrt n)⁻¹ ≤ _
      rw [eq,sub_div,div_self nz,← Real.sqrt_div_self]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hn.2.1 (by positivity)) _
    · filter_upwards [eventually_gt_atTop 0] with n np
      exact (div_le_one (by positivity : (0:ℝ) < n)).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hm : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (ratio.pos_mul_atTop (by norm_num) nt).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  apply fromBasis C m (fun n => 2^(r n)) base hm ratio
  · filter_upwards [h] with n hn
    simpa using hn.1
  · filter_upwards [h,sub] with n hn eq
    apply numericBasis hn.2.2
    linarith

#print axioms reduction
end RootSums



namespace RootSums
theorem massStep (n : ℕ) :
    mass (n+1) ≤ mass n + 2 * Real.log ((n:ℝ)+2) := by
  let f (p : ℝ × ℕ) := p.1 + Real.sqrt p.2
  have sub : upto (n+1) ⊆ ((upto n ×ˢ range ((n+2)^2)).image f) := by
    intro x hx0
    obtain ⟨hr,le⟩ := memU.mp hx0
    apply mem_image.mpr
    cases hr with
    | zero =>
      refine ⟨(0,0),mem_product.mpr ⟨memU.mpr ⟨Rep.zero,by positivity⟩,
        mem_range.mpr (by dsimp; positivity)⟩, by simp [f]⟩
    | @step x k hk hx =>
      have one : (1:ℝ) ≤ Real.sqrt k := by
        rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
        exact_mod_cast hk
      push_cast at le
      refine ⟨(x,k),mem_product.mpr ⟨memU.mpr ⟨hx,by dsimp; linarith⟩,mem_range.mpr ?_⟩,rfl⟩
      have lt : (k:ℝ) < ((↑(n+2 : ℕ)):ℝ)^2 := by
        rw [← Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)]
        apply pow_lt_pow_left₀ (by push_cast; linarith [hx.nn]) (Real.sqrt_nonneg _) (by decide)
      exact_mod_cast lt
  have pos (m) : 0 < (upto m).card :=
    card_pos.mpr ⟨0,memU.mpr ⟨Rep.zero,by positivity⟩⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_product,card_range] at le
  have l := Real.log_le_log (Nat.cast_pos.mpr (pos (n+1)) : (0:ℝ) < (upto (n+1)).card)
    (Nat.cast_le.mpr le)
  have p := pos n
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow] at l
  push_cast at l
  exact l

theorem massGrowth (m n : ℕ) (h : m ≤ n) :
    mass n ≤ mass m + ((n:ℝ)-m) * (2 * Real.log ((n:ℝ)+2)) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have nn : (m:ℝ) ≤ n := by exact_mod_cast hn
    have l := Real.log_le_log (show 0 < (n:ℝ)+2 by positivity)
      (show (n:ℝ)+2 ≤ (↑(n+1:ℕ):ℝ)+2 by push_cast; linarith)
    push_cast at l ⊢
    nlinarith [massStep n,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr nn)]


theorem uniformEstimate : ∀ᶠ n : ℕ in atTop,
    |mass n - localMass n| ≤
      8 * Real.sqrt n * Real.log n + 16 * (Real.log n)^3 := by
  obtain ⟨r,h⟩ := parameters
  filter_upwards [h,eventually_ge_atTop 2] with n hn h2
  have nn : (2:ℝ) ≤ n := by exact_mod_cast h2
  have ln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have sn : Real.sqrt n ≤ n := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have sl : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have le : cap (r n)^3 ≤ n := by exact_mod_cast hn.2.1.trans sn
  let m := n - cap (r n)^3
  have eq : (m:ℝ) = (n:ℝ) - (cap (r n):ℝ)^3 := by
    unfold m
    rw [Nat.cast_sub le,Nat.cast_pow]
  obtain ⟨a⟩ := numericBasis (m:=m) hn.2.2 (by linarith)
  obtain ⟨b⟩ := construct a
  have bd := bounds b.cover
  have l := Real.log_le_log (show 0 < (n:ℝ)+2 by positivity)
    (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at l
  push_cast at l
  have small : Real.log (adjustments n b.w).card ≤ 16 * (Real.log n)^3 := by
    by_cases e : (adjustments n b.w).card = 0
    · rw [e,Nat.cast_zero,Real.log_zero]; positivity
    have v := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e) :
      (0:ℝ) < (adjustments n b.w).card) (Nat.cast_le.mpr (sizeAdj n b.w))
    rw [Nat.cast_pow,Real.log_pow] at v
    push_cast at v
    apply v.trans
    have hmul := mul_le_mul hn.1 l
      (Real.log_nonneg (by linarith : (1:ℝ) ≤ n+2)) (by positivity)
    exact hmul.trans (by ring_nf; exact le_rfl)
  have g := massGrowth m n (Nat.sub_le _ _)
  rw [eq] at g
  have up := mul_le_mul hn.2.1 l (Real.log_nonneg (by linarith : (1:ℝ) ≤ n+2))
    (Real.sqrt_nonneg _)
  have aux := mul_le_mul_of_nonneg_right sl ln
  have tail : 0 ≤ (Real.log n)^3 := by positivity
  rw [abs_le]
  constructor
  · linarith [massStep n,bd.2]
  · linarith [bd.1]

theorem localComparison :
    Tendsto (fun n => (mass n - localMass n) / scale n) atTop (𝓝 0) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)
    ).tendsto_div_nhds_zero.comp nt
  have j := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) (show (0:ℝ) < 2/3 by norm_num)
    ).tendsto_div_nhds_zero.comp nt
  have total := (h.const_mul 8).add (j.const_mul 16)
  rw [mul_zero,mul_zero,add_zero] at total
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ _ (𝓝 (0:ℝ)) from
    (neg_zero (G:=ℝ)) ▸ total.neg) total
  all_goals
    filter_upwards [uniformEstimate,eventually_gt_atTop 0] with n hn np
    have hp : (0:ℝ) < n := by positivity
    have eq : (8 * Real.sqrt n * Real.log n + 16 * (Real.log n)^3) / scale n =
        8 * (Real.log n / (n:ℝ)^(1/6:ℝ)) + 16 * ((Real.log n)^3 / (n:ℝ)^(2/3:ℝ)) := by
      rw [add_div,scale,Real.sqrt_eq_rpow,← mul_div_assoc,← mul_div_assoc]
      congr 1
      rw [show (2/3:ℝ) = 1/2 + 1/6 by norm_num,Real.rpow_add hp]
      field_simp
    have v := div_le_div_of_nonneg_right hn (show 0 ≤ scale n from
      Real.rpow_nonneg (by positivity) _)
    rw [eq,← abs_of_pos (show 0 < scale n from Real.rpow_pos_of_pos hp _),← abs_div] at v
    simp only [Function.comp_apply,Real.rpow_natCast]
    first | exact (abs_le.mp v).1 | exact (abs_le.mp v).2

#print axioms localComparison


theorem natRep (n : ℕ) : Rep (n:ℝ) := by
  induction n with
  | zero => simpa using Rep.zero
  | succ n ih => simpa using Rep.step 1 (by decide) ih

theorem positiveWindow (n : ℕ) : 0 < (window n (width n)).card := by
  apply card_pos.mpr
  refine ⟨n,exactWindow.mpr ⟨natRep n,le_rfl,?_⟩⟩
  exact lt_add_of_pos_right _ (Real.exp_pos _)

theorem sameLimit (C : ℝ) :
    Tendsto (fun n => mass n / scale n) atTop (𝓝 C) ↔
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) := by
  refine ⟨reduction C,fun hl => ?_⟩
  have h := localComparison.add hl
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  rw [sub_div,sub_add_cancel]

#print axioms positiveWindow
#print axioms uniformEstimate
#print axioms sameLimit
end RootSums

