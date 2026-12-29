import CleanHRT.Transport
import CleanHRT.Exact

/-! A uniform integrable tail for the scaled gradient outside the footprint of one tooth. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def decay (s : Plane) := ((1 + ‖s‖)^3)⁻¹

lemma decay_int : Integrable decay := by
  have h : (Module.finrank ℝ Plane : ℝ) < 3 := by norm_num [Plane,Module.finrank_prod]
  have t : Integrable (fun s : Plane => (1 + ‖s‖) ^ (-(3:ℝ))) := integrable_one_add_norm h
  have e (s : Plane) : (1+‖s‖)^(-(3:ℝ)) = decay s := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  simpa only [e] using t

lemma decay_pos (s : Plane) : 0 < decay s := by unfold decay; positivity

private lemma kernel_tail (r : ℝ) :
    |P r| * (1+|r|)^3 ≤ 8 ∧ |r*P r| * (1+|r|)^3 ≤ 8 := by
  have e : (1+|r|)^2 ≤ 2*(1+r^2) := by nlinarith [sq_abs r,sq_nonneg (1-|r|)]
  have ep : (1+|r|)^4 ≤ 4*(1+r^2)^2 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) e 2]
  have k : |P r| * (1+|r|)^4 ≤ 8 := by
    rw [abs_of_nonneg (P_nonneg _),P]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (1+r^2))]
  rw [abs_mul]
  constructor <;> nlinarith [mul_nonneg (abs_nonneg (P r)) (pow_nonneg (show 0 ≤ 1+|r| by positivity) 3),
    mul_nonneg (mul_nonneg (abs_nonneg (P r)) (abs_nonneg r))
      (pow_nonneg (show 0 ≤ 1+|r| by positivity) 3)]

lemma E_tail {a : ℝ → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C ≥ 0, ∀ s ∈ upper, s.1 ∉ Metric.thickening δ (tsupport a) →
      ∀ k : ℝ → ℝ, (∀ r, |k r| * (1+|r|)^3 ≤ 8) →
      |E k a s| ≤ C * s.2^2 * decay s := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  let L := (1+|R|)/δ + 1
  have l0 : 0 < L := by unfold L; positivity
  have ia := (ha.abs.integrable_of_hasCompactSupport hc.abs (μ := volume))
  have inon : 0 ≤ ∫ x, |a x| := integral_nonneg fun x => abs_nonneg _
  refine ⟨8*L^3*(∫ x, |a x|),by positivity,fun s hs hfar k hk => ?_⟩
  have hz : 0 < s.2 := hs
  have i := (ia.comp_sub_left s.1).comp_mul_left' hz.ne'
  have ip := decay_pos s
  refine (norm_integral_le_of_norm_le (f := fun r => k r*a (s.1-s.2*r))
    (i.const_mul (8*L^3*s.2^3*decay s)) (.of_forall fun r => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases h : a (s.1-s.2*r) = 0
    · simp [h]
    have ht := subset_tsupport a h
    have hh : δ ≤ |s.2*r| := by
      by_contra! hf
      apply hfar
      exact Metric.mem_thickening_iff.mpr ⟨_,ht,by rwa [Real.dist_eq,sub_sub_cancel]⟩
    rw [abs_mul, abs_of_pos hz] at hh
    have hr : |s.1-s.2*r| ≤ |R| := (hR _ ht).trans (le_abs_self _)
    have H : 1+‖s‖ ≤ L*s.2*(1+|r|) := by
      have H1 : 1+|R| ≤ (1+|R|)/δ*(s.2*|r|) := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+|R| by positivity)]
      have H2 : |s.1| ≤ |R| + s.2*|r| := by
        have t := abs_add_le (s.1-s.2*r) (s.2*r)
        rw [sub_add_cancel,abs_mul,abs_of_pos hz] at t
        linarith
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hz,add_max]
      unfold L
      apply max_le <;> nlinarith [show 0 ≤ (1+|R|)/δ*s.2 by positivity,abs_nonneg r,abs_nonneg R]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold decay
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H 3) (abs_nonneg _)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right (hk r) (show 0 ≤ L^3*s.2^3 by positivity)])
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => |a (s.1-x)|),
      integral_sub_left_eq_self (fun x => |a x|),abs_of_pos (inv_pos.2 hz),smul_eq_mul]
    field_simp

theorem pd_far {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C ≥ 0, ∀ s ∈ upper, s.1 ∉ Metric.thickening δ (tsupport a) →
      ∀ i, |pd i (ext a) s| ≤ C * s.2^2 * decay s := by
  obtain ⟨C,hC,h⟩ := E_tail (contDiff_infty_iff_deriv.mp ha).2.continuous hc.deriv hd
  refine ⟨C,hC,fun s hs ht i => ?_⟩
  have H : s.1 ∉ Metric.thickening δ (tsupport (deriv a)) := by
    intro he
    obtain ⟨x,hx,e⟩ := Metric.mem_thickening_iff.mp he
    exact ht (Metric.mem_thickening_iff.mpr ⟨x,tsupport_deriv_subset hx,e⟩)
  fin_cases i
  · change |pd 0 (ext a) s| ≤ _
    rw [(pd_ext ha hc).1]
    exact h s hs H _ fun r => (kernel_tail r).1
  · change |pd 1 (ext a) s| ≤ _
    rw [(pd_ext ha hc).2,abs_neg]
    exact h s hs H _ fun r => (kernel_tail r).2

end CleanHRT
