import CleanSecond.Iface

/-! Bounds for the linear extension: kernel tails away from the support, derivative formulas. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace LB

lemma p_tail (r : ℝ) : |P r| * (1+|r|)^4 ≤ 8 := by
  have e : (1+|r|)^2 ≤ 2*(1+r^2) := by nlinarith [sq_abs r,sq_nonneg (1-|r|)]
  have ep : (1+|r|)^4 ≤ 4*(1+r^2)^2 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) e 2]
  rw [abs_of_nonneg (P_nonneg _),P]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (1+r^2))]

lemma p_tail3 (r : ℝ) : |P r| * (1+|r|)^3 ≤ 8 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (p_tail r)
  exact pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by norm_num)

lemma p_tail2 (r : ℝ) : |P r| * (1+|r|)^2 ≤ 8 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (p_tail r)
  exact pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by norm_num)

lemma rp_tail3 (r : ℝ) : |r * P r| * (1+|r|)^3 ≤ 8 := by
  refine le_trans ?_ (p_tail r)
  have : 0 ≤ |P r| * (1+|r|)^3 := by positivity
  rw [abs_mul]; nlinarith

lemma rp_tail2 (r : ℝ) : |r * P r| * (1+|r|)^2 ≤ 8 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (rp_tail3 r)
  exact pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by norm_num)

lemma r2p_tail2 (r : ℝ) : |r * (r * P r)| * (1+|r|)^2 ≤ 8 := by
  refine le_trans ?_ (rp_tail3 r)
  have : 0 ≤ |r * P r| * (1+|r|)^2 := by positivity
  rw [abs_mul r]; nlinarith

/-- `E_tail` with a general power, and also at heights `z ≥ δ`. -/
lemma tail {a : ℝ → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∃ C, ∀ s ∈ upper, ¬ Near δ a s → ∀ k : ℝ → ℝ, (∀ r, |k r| * (1+|r|)^(n+1) ≤ 8) →
      |E k a s| ≤ C * s.2^n / rho s^(n+1) := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  let L := (1+|R|)/δ + 1
  have l0 : 0 < L := by unfold L; positivity
  have ia := (ha.abs.integrable_of_hasCompactSupport hc.abs (μ := volume))
  refine ⟨8*L^(n+1)*(∫ x, |a x|),fun s hs hfar k hk => ?_⟩
  have hz : 0 < s.2 := hs
  have i := (ia.comp_sub_left s.1).comp_mul_left' hz.ne'
  have ip := rhoS_pos s
  refine (norm_integral_le_of_norm_le (f := fun r => k r*a (s.1-s.2*r))
    (i.const_mul (8*L^(n+1)*s.2^(n+1)/rho s^(n+1))) (.of_forall fun r => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases h : a (s.1-s.2*r) = 0
    · simp [h]
    have ht := subset_tsupport a h
    have hh : δ ≤ s.2*(1+|r|) := by
      by_contra! hf
      have h0 : 0 ≤ s.2*|r| := by positivity
      refine hfar ⟨by linarith, Metric.mem_thickening_iff.mpr ⟨_,ht,?_⟩⟩
      rw [Real.dist_eq,sub_sub_cancel,abs_mul,abs_of_pos hz]; linarith
    have hr : |s.1-s.2*r| ≤ |R| := (hR _ ht).trans (le_abs_self _)
    have H : rho s ≤ L*s.2*(1+|r|) := by
      have H1 : 1+|R| ≤ (1+|R|)/δ*(s.2*(1+|r|)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      have H2 : |s.1| ≤ |R| + s.2*|r| := by
        have t := abs_add_le (s.1-s.2*r) (s.2*r)
        rw [sub_add_cancel,abs_mul,abs_of_pos hz] at t
        linarith
      have H3 : L*s.2*(1+|r|) = (1+|R|)/δ*(s.2*(1+|r|)) + s.2 + s.2*|r| := by unfold L; ring
      have H4 : 0 ≤ s.2*|r| := by positivity
      rw [H3, rho, Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hz,add_max]
      apply max_le <;> linarith [abs_nonneg R]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    calc |k r| * rho s^(n+1) ≤ |k r| * (L*s.2*(1+|r|))^(n+1) := by gcongr
      _ = |k r| * (1+|r|)^(n+1) * (L^(n+1)*s.2^(n+1)) := by rw [mul_pow,mul_pow]; ring
      _ ≤ 8 * (L^(n+1)*s.2^(n+1)) := by gcongr; exact hk r
      _ = _ := by ring
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => |a (s.1-x)|),
      integral_sub_left_eq_self (fun x => |a x|),abs_of_pos (inv_pos.2 hz),smul_eq_mul]
    field_simp
    ring

lemma near_deriv {a : ℝ → ℝ} {δ : ℝ} {s : Plane} (h : Near δ (deriv a) s) : Near δ a s :=
  ⟨h.1, Metric.thickening_subset_of_subset δ tsupport_deriv_subset h.2⟩

section formulas
variable {a : ℝ → ℝ}

lemma sm1 (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.1 ha).2

lemma pd_two (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (s : Plane) :
    pd 0 (pd 0 (ext a)) s = E P (deriv (deriv a)) s ∧
    pd 1 (pd 0 (ext a)) s = -E (fun r => r * P r) (deriv (deriv a)) s ∧
    pd 0 (pd 1 (ext a)) s = -E (fun r => r * P r) (deriv (deriv a)) s ∧
    pd 1 (pd 1 (ext a)) s = E (fun r => r * (r * P r)) (deriv (deriv a)) s := by
  obtain ⟨B, -, b1, b2⟩ := profile_bounds ha hc
  have h1 := sm1 ha
  have d1 := E_hasFDerivAt P_int rP_int (h1.of_le (by simp)) b1 b2 s
  have d2 := (E_hasFDerivAt rP_int r2P_int (h1.of_le (by simp)) b1 b2 s).neg
  have d3 : fderiv ℝ (fun s => -E (fun r => r * P r) (deriv a) s) s = _ := d2.fderiv
  refine ⟨?_,?_,?_,?_⟩
  · rw [(pd_ext ha hc).1]; simp [pd, pbasis, d1.fderiv]
  · rw [(pd_ext ha hc).1]; simp [pd, pbasis, d1.fderiv]
  · rw [(pd_ext ha hc).2, pd, d3]; simp [pbasis]
  · rw [(pd_ext ha hc).2, pd, d3]; simp [pbasis]

lemma pd_diff (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (i : Fin 2) (s : Plane) :
    DifferentiableAt ℝ (pd i (ext a)) s :=
  ((ext_contDiff ha hc).continuous_fderiv (by norm_num) |> fun _ =>
    (((ext_contDiff ha hc).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) s).clm_apply
      (differentiableAt_const _))

lemma pd_bq (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {s : Plane} (hs : s ∈ upper) :
    pd 0 (bq a) s = pd 0 (pd 1 (ext a)) s / s.2 ∧
    pd 1 (bq a) s = (pd 1 (pd 1 (ext a)) s - bq a s) / s.2 := by
  have hz : s.2 ≠ 0 := ne_of_gt hs
  have h1 := (pd_diff ha hc 1 s).hasFDerivAt
  have h2 : HasFDerivAt (fun s : Plane => s.2⁻¹) _ s :=
    (hasDerivAt_inv hz).comp_hasFDerivAt s
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) s)
  have h3 : HasFDerivAt (bq a) _ s := h1.mul h2
  constructor
  · rw [pd, h3.fderiv]; simp [pbasis, pd]; ring
  · rw [pd, h3.fderiv]; simp [pbasis, pd, bq]; field_simp; ring

lemma pd0_bq (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {s : Plane} (hs : s ∈ upper) :
    pd 0 (bq a) s = bq (deriv a) s := by
  rw [(pd_bq ha hc hs).1, (pd_two ha hc s).2.2.1, bq, (pd_ext (sm1 ha) hc.deriv).2]

end formulas
end LB
end CleanHRT
