import Complete
open Filter Topology
noncomputable section
namespace RootSums
theorem powerCap (q : ℝ) {n r : ℕ} (np : 0 < n) (l : 4 ≤ Real.log n)
    (ll : 1 ≤ Real.log (Real.log n))
    (lim : 330 * Real.log (Real.log n)^2 ≤ q * Real.log n)
    (high : (2:ℝ)^r ≤ 8 * Real.log n ^ 2) :
    (cap r : ℝ)^3 ≤ (n:ℝ)^q := by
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
  rw [Real.log_rpow (by positivity),Real.log_pow,cap,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have h1 := mul_le_mul_of_nonneg_left ltwo.2 (Nat.cast_nonneg (α:=ℝ) r)
  have h2 := mul_le_mul_of_nonneg_left ltwo.2 (show (0:ℝ) ≤ (r:ℝ)*r by positivity)
  nlinarith [sq_nonneg (Real.log (Real.log n)-1)]

theorem powerEstimate (q : ℝ) (hq : 0 < q) : ∀ᶠ n : ℕ in atTop,
    unitMass n - localMass n ≤
      8 * (n:ℝ)^q * Real.log n + 16 * (Real.log n)^3 := by
  obtain ⟨r,h⟩ := parameters
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ll := Real.tendsto_log_atTop.comp l
  have sm := (isLittleO_log_rpow_rpow_atTop (↑(2:ℕ)) (show (0:ℝ) < 1 by norm_num)
    ).tendsto_div_nhds_zero.comp l
  filter_upwards [h,eventually_ge_atTop 2,l.eventually (eventually_ge_atTop 4),
    ll.eventually (eventually_ge_atTop 1),sm.eventually (gt_mem_nhds
      (show (0:ℝ) < q/330 by positivity))] with n hn h2 a b c
  simp only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one] at a b c
  have v := (div_lt_iff₀ (show 0 < Real.log n by linarith)).mp c
  have cp := powerCap q (r:=r n) (show 0 < n by omega) a b (by linarith) hn.1
  have nn : (2:ℝ) ≤ n := by exact_mod_cast h2
  have ln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have sn : Real.sqrt n ≤ n := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have sl : 1 ≤ (n:ℝ)^q := Real.one_le_rpow (by linarith) hq.le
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
  have up := mul_le_mul cp l (Real.log_nonneg (by linarith : (1:ℝ) ≤ n+2))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have aux := mul_le_mul_of_nonneg_right sl ln
  linarith [massStep n,(compareUnit n).2,bd.1]


/-- The log-count loss from shrinking the window is smaller than every positive power. -/
theorem subpowerGap (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n : ℕ => (unitMass n - localMass n) / (n:ℝ)^ε) atTop (𝓝 0) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_atTop (half_pos he)).tendsto_div_nhds_zero.comp nt
  have j := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) he).tendsto_div_nhds_zero.comp nt
  have total := (h.const_mul 8).add (j.const_mul 16)
  rw [mul_zero,mul_zero,add_zero] at total
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
  · filter_upwards with n
    exact div_nonneg (sub_nonneg.mpr (compareUnit n).1) (by positivity)
  · filter_upwards [powerEstimate _ (half_pos he),eventually_gt_atTop 0] with n hn np
    have hp : (0:ℝ) < n := by positivity
    apply (div_le_div_of_nonneg_right hn (Real.rpow_nonneg hp.le ε)).trans_eq
    simp only [Function.comp_apply,Real.rpow_natCast]
    rw [add_div,← mul_div_assoc,← mul_div_assoc]
    congr 1
    have eq : (n:ℝ)^ε = (n:ℝ)^(ε/2) * (n:ℝ)^(ε/2) := by
      rw [← Real.rpow_add hp, add_halves]
    rw [eq]
    field_simp

/-- Any power-scale error estimate for the unit interval transfers to the short one. -/
theorem transferError (f : ℕ → ℝ) (ε K : ℝ) (he : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, |unitMass n - f n| ≤ K * (n:ℝ)^ε) :
    ∀ᶠ n : ℕ in atTop, |localMass n - f n| ≤ (K+1) * (n:ℝ)^ε := by
  filter_upwards [h,(subpowerGap ε he).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with n hn hg np
  have g := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^ε)).mp hg
  rw [abs_le] at hn ⊢
  constructor <;> linarith [(compareUnit n).1]

#print axioms subpowerGap
#print axioms transferError
end RootSums

