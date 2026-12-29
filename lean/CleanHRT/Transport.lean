import CleanHRT.Extension

/-! Horizontal mass conservation, and decay outside any fixed neighborhood of the support. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

variable {a : ℝ → ℝ}

theorem ext_mass (ha : Continuous a) (hc : HasCompactSupport a) (z : ℝ) :
    Integrable (fun y => ext a (y,z)) ∧ (∫ y, ext a (y,z)) = ∫ y, a y := by
  have ia := ha.integrable_of_hasCompactSupport hc (μ := volume)
  let F (r y : ℝ) := P r * a (y - z*r)
  have it : Integrable (Function.uncurry F) (volume.prod volume) := by
    have cp := P_continuous
    refine (integrable_prod_iff (by unfold Function.uncurry F; fun_prop)).2
      ⟨.of_forall fun r => (ia.comp_sub_right (z*r)).const_mul (P r), ?_⟩
    simp only [Function.uncurry, F, norm_mul, integral_const_mul,
      integral_sub_right_eq_self (fun x => ‖a x‖)]
    exact P_int.norm.mul_const _
  refine ⟨it.integral_prod_right, ?_⟩
  change (∫ y, ∫ r, F r y) = _
  rw [← integral_integral_swap it]
  simp only [F, integral_const_mul, integral_sub_right_eq_self, integral_mul_const, integral_P, one_mul]

theorem ext_weight_integrable (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hn : ∀ y, 0 ≤ a y) :
    Integrable (fun s : Plane => ext a s * (1 + s.2 ^ 2)⁻¹) := by
  have cp := (ext_contDiff ha hc).continuous
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff' (by fun_prop)).2
    ⟨.of_forall fun z => (ext_mass ha.continuous hc z).1.mul_const _, ?_⟩
  have e (z : ℝ) : (∫ y, ‖ext a (y,z) * (1 + z ^ 2)⁻¹‖) = (∫ y, a y) * (1 + z ^ 2)⁻¹ := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ext_nonneg hn _),
      abs_of_nonneg (show (0:ℝ) ≤ (1+z^2)⁻¹ by positivity), integral_mul_const,
      (ext_mass ha.continuous hc z).2]
  simp only [e]
  exact integrable_inv_one_add_sq.const_mul _

lemma ext_le_one (ha : ∀ y, a y ≤ 1) (hc : Continuous a) (hk : HasCompactSupport a)
    (s : Plane) : ext a s ≤ 1 := by
  obtain ⟨B,b⟩ := hk.exists_bound_of_continuous hc
  exact (integral_mono (E_integrable P_int hc b s) P_int
    (fun r => mul_le_of_le_one_right (P_nonneg r) (ha _))).trans_eq integral_P

/-- The cubic estimate has a constant proportional to the mass, independent of derivatives. -/
theorem ext_far (ha : Continuous a) (hc : HasCompactSupport a) (hn : ∀ y, 0 ≤ a y)
    {δ : ℝ} (hδ : 0 < δ) (s : Plane) (hz : 0 < s.2)
    (hfar : ∀ x, a x ≠ 0 → δ ≤ |s.1 - x|) :
    ext a s ≤ (2 / (Real.pi * δ^4) * (∫ x, a x)) * s.2^3 := by
  have ia := ha.integrable_of_hasCompactSupport hc (μ := volume)
  have i := (ia.comp_sub_left s.1).comp_mul_left' hz.ne'
  obtain ⟨B,b⟩ := hc.exists_bound_of_continuous ha
  refine (integral_mono (E_integrable P_int ha b s)
    (i.const_mul (2 * s.2^4 / (Real.pi * δ^4))) ?_).trans_eq ?_
  · intro r
    by_cases h : a (s.1 - s.2 * r) = 0
    · simp [h]
    refine mul_le_mul_of_nonneg_right ?_ (hn _)
    have ht := hfar _ h
    rw [sub_sub_cancel] at ht
    have he := pow_le_pow_left₀ hδ.le ht 4
    rw [Even.pow_abs (by decide : Even 4)] at he
    unfold P
    have := Real.pi_pos
    field_simp
    nlinarith [mul_nonneg (pow_nonneg hz.le 4) (sq_nonneg r), pow_nonneg hz.le 4]
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => a (s.1 - x)),
      integral_sub_left_eq_self, abs_of_pos (inv_pos.2 hz), smul_eq_mul]
    field_simp

end CleanHRT
