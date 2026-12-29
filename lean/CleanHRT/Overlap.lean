import CleanHRT.Transport
import CleanHRT.Assembly

/-! Two independent components of the shear and absolute integrability. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def xx (a : ℝ → ℝ) (s : Plane) := (E P (deriv (deriv a)) s -
  E (fun r => r * (r * P r)) (deriv (deriv a)) s) / 4

def xy (a : ℝ → ℝ) (s : Plane) := -E (fun r => r * P r) (deriv (deriv a)) s / 2

variable {a : ℝ → ℝ}

theorem shear_form (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (s : Plane) (hs : s ∈ upper) :
    shear (ext a) s = !![xx a s, xy a s; xy a s, -xx a s] := by
  obtain ⟨B, -, b1, b2⟩ := profile_bounds ha hc
  have h1 := (contDiff_infty_iff_deriv.1 ha).2
  have d1 := E_hasFDerivAt P_int rP_int (h1.of_le (by simp)) b1 b2 s
  have d2 := (E_hasFDerivAt rP_int r2P_int (h1.of_le (by simp)) b1 b2 s).neg
  have p00 : pd 0 (pd 0 (ext a)) s = E P (deriv (deriv a)) s := by
    rw [(pd_ext ha hc).1]; simp [pd, pbasis, d1.fderiv]
  have p10 : pd 1 (pd 0 (ext a)) s = -E (fun r => r * P r) (deriv (deriv a)) s := by
    rw [(pd_ext ha hc).1]; simp [pd, pbasis, d1.fderiv]
  have p11 : pd 1 (pd 1 (ext a)) s = E (fun r => r * (r * P r)) (deriv (deriv a)) s := by
    rw [(pd_ext ha hc).2, pd]
    have : fderiv ℝ (fun s => -E (fun r => r * P r) (deriv a) s) s = _ := d2.fderiv
    rw [this]; simp [pbasis]
  have ht := ext_pde ha hc (s := s) (ne_of_gt hs)
  rw [p00, p11, mul_div_assoc] at ht
  have he := pd_comm (s := s) (ext_contDiff ha hc).contDiffAt
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, xx, xy, he, p00, p11, p10] <;> linarith

lemma shear_components (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    Continuous (xx a) ∧ Continuous (xy a) ∧
    ∃ C, 0 ≤ C ∧ ∀ s, |xx a s| ≤ C ∧ |xy a s| ≤ C := by
  obtain ⟨B, -, -, b⟩ := profile_bounds ha hc
  have h2 := (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 ha).2).2.continuous
  have c0 := E_continuous P_int h2 b
  have c1 := E_continuous rP_int h2 b
  have c2 := E_continuous r2P_int h2 b
  refine ⟨(c0.sub c2).div_const _, c1.neg.div_const _, (∫ r, |P r|) * B +
    (∫ r, |r * P r|) * B + (∫ r, |r * (r * P r)|) * B, ?_, fun s => ?_⟩
  · have : 0 ≤ B := (abs_nonneg _).trans (b 0)
    positivity
  have b0 := E_bound P_int b s
  have b1 := E_bound rP_int b s
  have b2 := E_bound r2P_int b s
  have H := abs_sub (E P (deriv (deriv a)) s) (E (fun r => r * (r * P r)) (deriv (deriv a)) s)
  unfold xx xy
  rw [abs_div, abs_div, abs_neg]
  rw [abs_of_pos (by norm_num : (0:ℝ)<4), abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> linarith [le_trans (abs_nonneg _) b0, le_trans (abs_nonneg _) b1,
    le_trans (abs_nonneg _) b2]

variable {g : Fin 4 → ℝ → ℝ}

lemma Teeth.far_bound (hg : Teeth g) {δ : ℝ} (hδ : 0 < δ) (i : Fin 4) :
    ∃ C, 1 ≤ C ∧ ∀ s ∈ upper, s.1 ∉ Metric.thickening δ (tsupport (g i)) →
      ext (g i) s ≤ C * s.2^3 := by
  refine ⟨max 1 (2 / (Real.pi * δ^4) * (∫ x, g i x)), le_max_left _ _, fun s hs hx => ?_⟩
  refine (ext_far (hg.smooth i).continuous (hg.compact i) (hg.nonneg i) hδ s hs ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (le_of_lt hs) _))
  intro x h
  exact le_of_not_gt fun H => hx (Metric.mem_thickening_iff.2
    ⟨x, subset_tsupport _ h, by rwa [Real.dist_eq]⟩)

lemma Teeth.ext_le (hg : Teeth g) (i) (s) : ext (g i) s ≤ 1 :=
  ext_le_one (hg.le_one i) (hg.smooth i).continuous (hg.compact i) s

/-- Useful separately from the bounded shear. The weight itself has finite mass. -/
theorem overlap_weight (hg : Teeth g) :
    IntegrableOn (fun s => ext (g 0) s * ext (g 1) s / s.2^2) upper := by
  obtain ⟨δ,hδ,hd⟩ := (hg.separated (show (0:Fin 4) ≠ 1 by decide)).exists_thickenings
    (hg.compact 0) (isClosed_tsupport _)
  obtain ⟨A,hA,fa⟩ := hg.far_bound hδ 0
  obtain ⟨B,hB,fb⟩ := hg.far_bound hδ 1
  have L (i) := ext_weight_integrable (hg.smooth i) (hg.compact i) (hg.nonneg i)
  refine (((L 0).const_mul (B+1)).add ((L 1).const_mul (A+1))).integrableOn.mono' ?_ ?_
  · have c (i) := (ext_contDiff (hg.smooth i) (hg.compact i)).continuous
    exact (((c 0).mul (c 1)).measurable.div (measurable_snd.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  have hz : 0 < s.2 := hs
  have a0 := ext_nonneg (hg.nonneg 0) s
  have a1 := ext_nonneg (hg.nonneg 1) s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp
  have aux (x y C : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hC : 1 ≤ C) (h : y ≤ C * s.2^3) :
      x * y / s.2^2 ≤ (C+1) * (x * (1+s.2^2)⁻¹) := by
    have hy' : y ≤ C*s.2^2 := by
      by_cases hh : s.2 ≤ 1
      · exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hh (by decide))
          (by linarith))
      exact hy.trans (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (le_of_not_ge hh)))
    have t : y*(1+s.2^2) ≤ (C+1)*s.2^2 := by nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg s.2)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left t hx]
  by_cases h : s.1 ∈ Metric.thickening δ (tsupport (g 0))
  · exact (aux _ _ B a0 (hg.ext_le 1 s) hB (fb s hs (disjoint_left.1 hd h))).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity)))
  rw [mul_comm (ext (g 0) s) (ext (g 1) s)]
  exact (aux _ _ A a1 (hg.ext_le 0 s) hA (fa s hs h)).trans
    (le_add_of_nonneg_left (mul_nonneg (by linarith) (by positivity)))

theorem overlap_proof (hg : Teeth g) : OverlapIntegrable g := by
  intro h C
  let b := added g C
  have hb := added_smooth hg C
  have hc := added_compact hg C
  obtain ⟨cx,cy,M,hM,hxy⟩ := shear_components hb hc
  have H := (overlap_weight hg).mul_bdd
    (g := fun s => 2*h^2*(xx b s ^ 2 + xy b s ^ 2)) (c := 2*h^2*(M^2+M^2))
    (by unfold b; fun_prop) (.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (add_le_add (sq_le_sq.mpr ((hxy s).1.trans (le_abs_self _)))
        (sq_le_sq.mpr ((hxy s).2.trans (le_abs_self _)))) (by positivity))
  apply H.congr
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  simp only [shearSq, show shear (baseGraph g h C) s = (-h) • shear (ext (added g C)) s from shear_smul (-h) (ext_contDiff hb hc) s, shear_form hb hc s hs,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  simp [b]
  ring

end CleanHRT
