import Unit

open Filter Topology MeasureTheory SqrtSum
noncomputable section
namespace RootSums

def zeta3 : ℝ := ∑' j : ℕ, 1 / ((j:ℝ)+1)^3

def term (j : ℕ) (x : ℝ) := Real.exp (-Real.sqrt x) ^ (j+1) / ((j:ℝ)+1)

theorem termIntegral (j : ℕ) :
    (∫ x in Set.Ioi (0:ℝ), term j x) = 2 * (1 / ((j:ℝ)+1)^3) := by
  have h : 0 < (j:ℝ)+1 := by positivity
  have eq (x : ℝ) : term j x =
      Real.exp (-((j:ℝ)+1) * x^(1/2:ℝ)) / ((j:ℝ)+1) := by
    unfold term
    rw [← Real.exp_nat_mul,Real.sqrt_eq_rpow,Nat.cast_add,Nat.cast_one,mul_neg,neg_mul]
  simp_rw [eq]
  rw [integral_div,integral_exp_neg_mul_rpow (by norm_num) h,
    show (-1:ℝ)/(1/2) = -((2:ℕ):ℝ) by norm_num,
    show (1:ℝ)/(1/2) = ((2:ℕ):ℝ) by norm_num,
    Real.Gamma_nat_eq_factorial,Real.rpow_neg h.le,Real.rpow_natCast]
  norm_num [Nat.factorial]
  field_simp

theorem evaluate : Iz = 2 * zeta3 := by
  have hs : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0:ℝ))),
      HasSum (fun j => term j x) (G x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.sqrt_pos.mpr hx))
  have hi : Integrable (fun x => ∑' j, term j x) (volume.restrict (Set.Ioi (0:ℝ))) := by
    apply G_int.integrable.congr
    filter_upwards [hs] with x hx
    exact hx.tsum_eq.symm
  have meas (j : ℕ) : Continuous (term j) := by unfold term; fun_prop
  have H := hasSum_integral_of_dominated_convergence (F:=term) term
    (fun j => (meas j).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ term j x by unfold term; positivity)])
    (hs.mono fun _ h => h.summable) hi hs
  unfold Iz
  rw [← H.tsum_eq]
  simp_rw [termIntegral]
  exact tsum_mul_left

#print axioms evaluate

theorem repIff (x : ℝ) : Rep x ↔ ∃ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) ∧
    x = (s.map (fun k : ℕ => Real.sqrt (k:ℝ))).sum := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,by simp,by simp⟩
    | @step x k hk _ ih =>
      obtain ⟨s,h,e⟩ := ih
      refine ⟨k ::ₘ s,?_,?_⟩
      · intro j hj
        rcases Multiset.mem_cons.mp hj with rfl|hj
        · exact hk
        · exact h _ hj
      · simp [e,add_comm]
  · rintro ⟨s,h,rfl⟩
    induction s using Multiset.induction_on with
    | empty => simpa using Rep.zero
    | cons k s ih =>
      have hk := h k (by simp)
      have hs := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
      rw [Multiset.map_cons, Multiset.sum_cons,add_comm]
      exact Rep.step k hk hs

theorem unitEq (n : ℕ) : unitCount n = (window n 1).card := by
  have eq : XX n = ↑(window n 1) := by
    ext x
    change ((n:ℝ) ≤ x ∧ x < (n:ℝ)+1 ∧ _) ↔ x ∈ window n 1
    rw [window, Finset.mem_filter,memU,repIff]
    push_cast
    exact ⟨fun h => ⟨⟨h.2.2,h.2.1.le⟩,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1.1⟩⟩
  rw [unitCount,eq,Set.ncard_coe_finset]

def unitMass (n : ℕ) := Real.log (unitCount n)

theorem compareUnit (n : ℕ) :
    localMass n ≤ unitMass n ∧ unitMass n ≤ mass (n+1) := by
  have sub : window n (width n) ⊆ window n 1 := by
    intro x hx
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a,b,by linarith [width_le n]⟩
  have hn := positiveWindow n
  have le := Finset.card_le_card sub
  unfold unitMass
  rw [unitEq]
  exact ⟨Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr le),
    Real.log_le_log (Nat.cast_pos.mpr (hn.trans_le le))
    (Nat.cast_le.mpr (Finset.card_filter_le _ _))⟩

theorem stepNegligible :
    Tendsto (fun n : ℕ => 2 * Real.log ((n:ℝ)+2) / scale n) atTop (𝓝 0) := by
  have H := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)
    ).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have u := H.const_mul 4
  rw [mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards with n
    exact div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have le := Real.log_le_log (show 0 < (n:ℝ)+2 by positivity)
      (show (n:ℝ)+2 ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at le
    push_cast at le
    simp only [Function.comp_apply, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem shrink {C : ℝ} (H : Tendsto (fun n => unitMass n / scale n) atTop (𝓝 C)) :
    Tendsto (fun n => localMass n / scale n) atTop (𝓝 C) := by
  have lo := (H.sub stepNegligible).sub localComparison
  rw [sub_zero,sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo H
  · filter_upwards with n
    rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(compareUnit n).2,massStep n])
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (compareUnit n).1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)

def constant : ℝ := (81 * zeta3 / Real.pi ^ 2) ^ ((3:ℝ)⁻¹)

theorem result : Tendsto (fun n => localMass n / scale n) atTop (𝓝 constant) := by
  obtain ⟨k,hk,hcube,hlim⟩ := unitAsymptotic
  have he : constant = k := by
    unfold κ ρ at hcube
    rw [evaluate] at hcube
    have eq : 81 * zeta3 / Real.pi ^ 2 = k ^ 3 := by rw [hcube]; ring
    unfold constant
    rw [eq,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num]
    exact Real.pow_rpow_inv_natCast hk.le (by decide)
  rw [he]
  exact shrink hlim

theorem cumulative : Tendsto (fun n => mass n / scale n) atTop (𝓝 constant) :=
  (sameLimit constant).mpr result

#print axioms unitAsymptotic
#print axioms result
#print axioms cumulative

theorem zetaValue : (riemannZeta 3).re = zeta3 := by
  have h : riemannZeta 3 = (zeta3:ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num),zeta3,Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.cpow_ofNat _ 3]
    push_cast
    rfl
  rw [h,Complex.ofReal_re]

/-- Count distinct real values, not representations. -/
def values (n : ℕ) : Set ℝ := {x : ℝ | (n:ℝ) ≤ x ∧
  x < (n:ℝ) + Real.exp (-(Real.log n)^2) ∧
  ∃ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) ∧
    x = (s.map (fun k : ℕ => Real.sqrt (k:ℝ))).sum}

theorem values_eq (n : ℕ) : values n = ↑(window n (width n)) := by
  ext x
  change ((n:ℝ) ≤ x ∧ x < (n:ℝ) + width n ∧ _) ↔ x ∈ window n (width n)
  rw [exactWindow, repIff]
  tauto

theorem main :
    Tendsto (fun n : ℕ => Real.log (values n).ncard / (n:ℝ)^((2:ℝ)/3)) atTop
      (𝓝 ((81 * (riemannZeta 3).re / Real.pi^2) ^ ((3:ℝ)⁻¹))) := by
  simp only [values_eq, Set.ncard_coe_finset,zetaValue]
  exact result

#print axioms main
end RootSums

