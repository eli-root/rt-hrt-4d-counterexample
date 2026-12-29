import CleanSecond.RayA

/-! Piece C, part E: the hypotheses `Hyp` from the bounds `LinPack` of the linear solution. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray
variable {P Q B : Plane → ℝ} {h : ℝ}

/-- `T = P / (1 - h² P B)`, so that `c = λ / (1 - b λ) = -h T`. -/
def TT (P B : Plane → ℝ) (h : ℝ) (s : Plane) : ℝ := P s / (1 - h ^ 2 * (P s * B s))

lemma TT_bound {s : Plane} (hP : DifferentiableAt ℝ P s) (hB : DifferentiableAt ℝ B s)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) {p0 p1 b0 b1 : ℝ}
    (a0 : |P s| ≤ p0) (a1 : ‖fderiv ℝ P s‖ ≤ p1) (c0 : |B s| ≤ b0) (c1 : ‖fderiv ℝ B s‖ ≤ b1)
    (hm : h ^ 2 * (p0 * b0) ≤ 1 / 2) :
    |TT P B h s| ≤ 2 * p0 ∧ ‖fderiv ℝ (TT P B h) s‖ ≤ 4 * (p1 + p0 ^ 2 * b1) ∧
    |TT P B h s - P s| ≤ h ^ 2 * (2 * p0 * (p0 * b0)) ∧
    ‖fderiv ℝ (TT P B h) s - fderiv ℝ P s‖
      ≤ h ^ 2 * (4 * (p1 + p0 ^ 2 * b1) * (p0 * b0) + 2 * p0 * (p1 * b0 + p0 * b1)) := by
  have q0 : 0 ≤ p0 := (abs_nonneg _).trans a0
  have q1 : 0 ≤ p1 := (norm_nonneg _).trans a1
  have r0 : 0 ≤ b0 := (abs_nonneg _).trans c0
  have r1 : 0 ≤ b1 := (norm_nonneg _).trans c1
  have pb : |P s * B s| ≤ p0 * b0 := by rw [abs_mul]; gcongr
  have m1 : |h ^ 2 * (P s * B s)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    exact (by gcongr : _ ≤ h ^ 2 * (p0 * b0)).trans hm
  set d := 1 - h ^ 2 * (P s * B s) with hd
  have d1 : 1 / 2 ≤ d := by linarith [(abs_le.1 m1).2]
  have d0 : 0 < d := by linarith
  have di : d⁻¹ ≤ 2 := by rw [inv_le_comm₀ d0 (by norm_num)]; linarith
  have hT : |TT P B h s| ≤ 2 * p0 := by
    rw [TT, ← hd, abs_div, abs_of_pos d0, div_eq_mul_inv]
    calc _ ≤ p0 * 2 := by gcongr
      _ = _ := by ring
  have DPB := hP.hasFDerivAt.mul hB.hasFDerivAt
  have Dd := (DPB.const_mul (h ^ 2)).const_sub 1
  have DT := hP.hasFDerivAt.mul ((hasDerivAt_inv d0.ne').comp_hasFDerivAt s Dd)
  have hTd : HasFDerivAt (TT P B h)
      ((d⁻¹ ^ 2) • (fderiv ℝ P s + (h ^ 2 * P s ^ 2) • fderiv ℝ B s)) s := by
    have e : TT P B h = P * fun s => (1 - h ^ 2 * (P * B) s)⁻¹ := by
      funext x; simp [TT, div_eq_mul_inv]
    rw [e]
    refine DT.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    generalize hu : fderiv ℝ P s = A1
    generalize hv : fderiv ℝ B s = A2
    change P s * (-(d ^ 2)⁻¹ * -(h ^ 2 * (P s * A2 w + B s * A1 w))) + d⁻¹ * A1 w
      = d⁻¹ ^ 2 * (A1 w + h ^ 2 * P s ^ 2 * A2 w)
    have k : d⁻¹ * A1 w = d⁻¹ ^ 2 * (d * A1 w) := by field_simp
    rw [k, inv_pow]
    nth_rw 3 [hd]
    ring
  have DTb : ‖fderiv ℝ (TT P B h) s‖ ≤ 4 * (p1 + p0 ^ 2 * b1) := by
    rw [hTd.fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    have k1 : ‖fderiv ℝ P s + (h ^ 2 * P s ^ 2) • fderiv ℝ B s‖ ≤ p1 + p0 ^ 2 * b1 := by
      refine (norm_add_le _ _).trans (add_le_add a1 ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← sq_abs (P s)]
      calc _ ≤ 1 ^ 2 * p0 ^ 2 * b1 := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 ^ 2 * (p1 + p0 ^ 2 * b1) := by gcongr
      _ = _ := by norm_num
  have eS : ∀ x, 1 - h ^ 2 * (P x * B x) ≠ 0 → TT P B h x - P x = h ^ 2 * (TT P B h x * (P x * B x)) := by
    intro x hx
    have k : P x = TT P B h x * (1 - h ^ 2 * (P x * B x)) :=
      (div_mul_cancel₀ (P x) hx).symm
    linear_combination (-1) * k
  refine ⟨hT, DTb, ?_, ?_⟩
  · rw [eS s d0.ne', abs_mul, abs_of_nonneg (sq_nonneg h), abs_mul]
    gcongr
  · have ev : (fun x => TT P B h x - P x) =ᶠ[𝓝 s] fun x => h ^ 2 * (TT P B h x * (P x * B x)) := by
      have hc : ContinuousAt (fun x => 1 - h ^ 2 * (P x * B x)) s := Dd.continuousAt
      filter_upwards [hc.eventually_ne d0.ne'] with x hx using eS x hx
    have D2 := (hTd.differentiableAt.hasFDerivAt.mul DPB).const_mul (h ^ 2)
    rw [← fderiv_fun_sub hTd.differentiableAt hP, ev.fderiv_eq]
    refine (congrArg norm D2.fderiv).le.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [norm_smul, Pi.mul_apply, Real.norm_eq_abs, mul_comm]; gcongr
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [add_comm]
      refine add_le_add ?_ ?_
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]; gcongr
      · rw [norm_smul, Real.norm_eq_abs]; gcongr

end Ray
end CleanHRT
