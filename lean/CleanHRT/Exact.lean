import CleanHRT.Extension
import CleanHRT.Variation

/-!
# Eq. (3): the exact extremal surfaces on a null plane

`exact_null_graph` is proved in full: the graph `u = -h Φ_C, v = 0` is an embedded spacelike
extremal surface with the right edge, homologous to the region, for `H12`, `H123`, `H124`, `H1234`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- The shear scales, so `σ_H123 = -h (shear Φ₃)`. -/
theorem shear_smul (c : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (s : Plane) :
    shear (fun s => c * f s) s = c • shear f s := by
  have d : Differentiable ℝ f := hf.differentiable (by norm_num)
  have e : ∀ i, pd i (fun s => c * f s) = fun s => c * pd i f s := fun i => by
    funext x; unfold pd; rw [fderiv_const_mul (d x)]; rfl
  have e2 : ∀ i j, pd i (pd j fun s => c * f s) s = c * pd i (pd j f) s := by
    intro i j
    rw [e j]
    unfold pd
    rw [fderiv_const_mul]
    · rfl
    · exact pd_differentiable hf.contDiffAt j
  ext i j
  simp only [shear, Matrix.of_apply, Matrix.smul_apply, e2, smul_eq_mul]
  rw [e 1]
  split_ifs <;> ring

theorem added_smooth {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (I) : ContDiff ℝ ∞ (added g I) := by
  unfold added; exact ContDiff.sum fun i _ => hg.smooth i

theorem added_compact {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (I) : HasCompactSupport (added g I) := by
  have h2 := hg.compact 2
  have h3 := hg.compact 3
  by_cases i2 : (2 : Fin 4) ∈ I <;> by_cases i3 : (3 : Fin 4) ∈ I
  · rw [show added g I = g 2 + g 3 from funext fun y => by simp [add_eq, i2, i3]]
    exact h2.add h3
  · rw [show added g I = g 2 from funext fun y => by simp [add_eq, i2, i3]]; exact h2
  · rw [show added g I = g 3 from funext fun y => by simp [add_eq, i2, i3]]; exact h3
  · rw [show added g I = 0 from funext fun y => by simp [add_eq, i2, i3]]
    exact HasCompactSupport.zero

/-- **Eqs. (3), (4)**: the graphs `u = -h Φ_C, v = 0` satisfy the extremal equation, that is, their
expansion along `k` vanishes. -/
theorem baseGraph_expansion {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h : ℝ) (I : Finset (Fin 4))
    {s : Plane} (hs : s ∈ upper) : (shear (baseGraph g h I) s).trace = 0 := by
  have hs' : s.2 ≠ 0 := ne_of_gt hs
  have sm := added_smooth hg I
  have cp := added_compact hg I
  have := shear_smul (-h) (ext_contDiff sm cp) s
  have e : baseGraph g h I = fun s => -h * ext (added g I) s := rfl
  rw [e, this, Matrix.trace_smul, shear_trace, ext_pde sm cp hs']
  simp

/-- The surface `u = -h Φ_C, v = 0` of eq. (3), for the teeth 3, 4 in `I`. -/
def exactSurface (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) : Surface :=
  graphSurface fun s => (baseGraph g h I s, 0)

lemma E_bound {k g : ℝ → ℝ} (hk : Integrable k) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (s : Plane) :
    |E k g s| ≤ (∫ r, |k r|) * B := by
  have : ‖∫ r, k r * g (s.1 - s.2 * r)‖ ≤ ∫ r, |k r| * B :=
    norm_integral_le_of_norm_le (hk.abs.mul_const B) (.of_forall fun r => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  rwa [integral_mul_const] at this

/-- `Φ` and its slope are bounded. -/
lemma ext_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C, 0 ≤ C ∧ (∀ s, |ext g s| ≤ C) ∧ ∀ s, ‖fderiv ℝ (ext g) s‖ ≤ C := by
  obtain ⟨B, b0, b1, -⟩ := profile_bounds hg hc
  have hB : 0 ≤ B := (abs_nonneg _).trans (b0 0)
  have i1 : 0 ≤ ∫ r, |P r| := integral_nonneg fun _ => abs_nonneg _
  have i2 : 0 ≤ ∫ r, |r * P r| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(∫ r, |P r|) * B + (∫ r, |r * P r|) * B, by positivity, fun s => ?_, fun s => ?_⟩
  · have := E_bound P_int b0 s
    rw [ext_eq]
    nlinarith [mul_nonneg i2 hB]
  · rw [ext_eq, (E_hasFDerivAt P_int rP_int (hg.of_le (by simp)) b0 b1 s).fderiv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans
        (E_bound P_int b1 s)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans
        (E_bound rP_int b1 s)

/-- **Eq. (3)**: with teeth 1, 2 present, the graph `u = -h Φ_C, v = 0` is an exact extremal surface
with the right edge, homologous to the region, for `H12`, `H123`, `H124`, `H1234`. -/
theorem exact_null_graph (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ I : Finset (Fin 4), {0, 1} ⊆ I →
      IsCandidate (edge g h 0 I) (exactSurface g h I) := by
  choose C C0 Cb Cd using fun I => ext_bounds (added_smooth hg I) (added_compact hg I)
  have hS : 0 ≤ ∑ I, C I := Finset.sum_nonneg fun I _ => C0 I
  refine ⟨1 / (10 * (1 + ∑ I, C I)), by positivity, fun h hh I hI => ?_⟩
  have hCI : C I ≤ ∑ I, C I := Finset.single_le_sum (fun I _ => C0 I) (Finset.mem_univ I)
  have hsmall : h * C I ≤ 1 / 10 := by
    have h1 : h * (10 * (1 + ∑ I, C I)) < 1 := by
      have := hh.2; rwa [lt_div_iff₀ (by positivity)] at this
    nlinarith [hh.1, mul_le_mul_of_nonneg_left hCI hh.1.le]
  have hc2 : ContDiff ℝ 2 (baseGraph g h I) :=
    contDiff_const.mul (ext_contDiff (added_smooth hg I) (added_compact hg I))
  have hd : Differentiable ℝ (baseGraph g h I) := hc2.differentiable (by norm_num)
  have hfd : ∀ s, ‖fderiv ℝ (baseGraph g h I) s‖ ≤ 1 / 10 := fun s => by
    have e : fderiv ℝ (baseGraph g h I) s = (-h) • fderiv ℝ (ext (added g I)) s :=
      fderiv_const_mul
        ((ext_contDiff (added_smooth hg I) (added_compact hg I)).differentiable (by norm_num) s) _
    rw [e, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hh.1]
    exact (mul_le_mul_of_nonneg_left (Cd I s) hh.1.le).trans hsmall
  have hr : removed g I = 0 := by
    funext y
    have h0 : (0 : Fin 4) ∈ I := hI (by simp)
    have h1 : (1 : Fin 4) ∈ I := hI (by simp)
    simp [rem_eq, h0, h1]
  refine ⟨isSpacelikeSurface_graph (hc2.contDiffOn.prodMk contDiffOn_const) fun s hs => ?_,
    isExtremal_null hc2.contDiffOn fun s hs => baseGraph_expansion hg h I hs, ?_⟩
  · rw [((hd s).hasFDerivAt.prodMk (hasFDerivAt_const (0:ℝ) s)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    have h1 := (fderiv ℝ (baseGraph g h I) s).le_of_opNorm_le (hfd s) w
    simpa [Prod.norm_def] using h1
  · have lip : ∀ s s' : Plane, |baseGraph g h I s - baseGraph g h I s'| ≤ 1 / 10 * ‖s - s'‖ :=
      fun s s' => convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => hd x)
        (fun x _ => hfd x) (mem_univ s') (mem_univ s)
    refine homologous_graph _ _ (fun s => -(baseGraph g h I s) / 2) (fun s => baseGraph g h I s / 2)
      (by have := hc2.continuous; fun_prop) (1 / 10) (1 / 10) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · intro s
      have h1 := mul_le_mul_of_nonneg_left (Cb I s) hh.1.le
      have : |baseGraph g h I s| = h * |ext (added g I) s| := by
        rw [baseGraph, abs_mul, abs_neg, abs_of_pos hh.1]
      rw [abs_div, this, abs_two]
      linarith [mul_nonneg hh.1.le (abs_nonneg (ext (added g I) s))]
    · intro s s' _ _
      have h1 := lip s s'
      have h2 : ‖s - s'‖ ^ 2 ≤ (s.1 - s'.1) ^ 2 + (s.2 - s'.2) ^ 2 := by
        rw [Prod.norm_def]
        rcases max_choice ‖(s - s').1‖ ‖(s - s').2‖ with e | e <;> rw [e] <;>
          simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sq_abs] <;>
          nlinarith [sq_nonneg (s.1 - s'.1), sq_nonneg (s.2 - s'.2)]
      have h3 : (baseGraph g h I s - baseGraph g h I s') ^ 2 ≤ (1 / 10 * ‖s - s'‖) ^ 2 := by
        rw [← sq_abs (baseGraph g h I s - _)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : (baseGraph g h I s / 2 - baseGraph g h I s' / 2) ^ 2
          = (baseGraph g h I s - baseGraph g h I s') ^ 2 / 4 := by ring
      show (baseGraph g h I s / 2 - baseGraph g h I s' / 2) ^ 2 ≤ _
      rw [h4]
      nlinarith [sq_nonneg (baseGraph g h I s - baseGraph g h I s'), sq_nonneg ‖s - s'‖]
    · intro y
      simp [edge, uEdge, vEdge, hr, baseGraph, ext_boundary]
    · intro y
      simp [edge, uEdge, vEdge, hr, baseGraph, ext_boundary]
    · intro s _
      ext <;> simp <;> ring

end CleanHRT
