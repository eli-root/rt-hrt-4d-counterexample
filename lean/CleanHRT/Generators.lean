import CleanHRT.Overlap

/-! The mixed area calculation on a fixed set of generators. This integral
does not implement the cutoff on the displaced point. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- The slope in the z direction vanishes at least linearly. -/
theorem radial_bound {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ upper, |pd 1 (ext a) s / s.2| ≤ C := by
  obtain ⟨B,-,b1,b2⟩ := profile_bounds ha hc
  have h1 := (contDiff_infty_iff_deriv.1 ha).2
  refine ⟨(∫ r, |P r|) * B + (∫ r, |r * (r * P r)|) * B, ?_,fun s hs => ?_⟩
  · have : 0 ≤ B := (abs_nonneg _).trans (b1 0)
    positivity
  have d1 := E_hasFDerivAt P_int rP_int (h1.of_le (by simp)) b1 b2 s
  have d2 := (E_hasFDerivAt rP_int r2P_int (h1.of_le (by simp)) b1 b2 s).neg
  have p00 : pd 0 (pd 0 (ext a)) s = E P (deriv (deriv a)) s := by
    rw [(pd_ext ha hc).1]; simp [pd, pbasis, d1.fderiv]
  have p11 : pd 1 (pd 1 (ext a)) s = E (fun r => r * (r * P r)) (deriv (deriv a)) s := by
    rw [(pd_ext ha hc).2, pd]
    have : fderiv ℝ (fun s => -E (fun r => r * P r) (deriv a) s) s = _ := d2.fderiv
    rw [this]; simp [pbasis]
  have ht := ext_pde ha hc (s := s) (ne_of_gt hs)
  rw [p00,p11,mul_div_assoc] at ht
  have H := (abs_add_le _ _).trans (add_le_add (E_bound P_int b2 s) (E_bound r2P_int b2 s))
  rw [abs_le] at H ⊢
  constructor <;> linarith

theorem shear_sq_bound {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ upper, |shearSq (ext a) s| ≤ C := by
  obtain ⟨-, -, M, hM, h⟩ := shear_components ha hc
  refine ⟨4*M^2, by positivity, fun s hs => ?_⟩
  have a1 := sq_le_sq.mpr ((h s).1.trans (le_abs_self _))
  have a2 := sq_le_sq.mpr ((h s).2.trans (le_abs_self _))
  simp [shearSq, shear_form ha hc s hs, Matrix.trace_fin_two]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (xx a s),sq_nonneg (xy a s)]

variable {g : Fin 4 → ℝ → ℝ}

lemma gen_safe (hg : Teeth g) (C : Finset (Fin 4)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ upper, ∀ l : ℝ, |l| ≤ 2*h →
      0 < 1 - pd 1 (baseGraph g h C) s / (2*s.2) * l ∧
      0 < (1 + l • shear (baseGraph g h C) s).det := by
  have ha := added_smooth hg C
  have hc := added_compact hg C
  have cf := ext_contDiff ha hc
  obtain ⟨A,hA,r⟩ := radial_bound ha hc
  obtain ⟨B,hB,u⟩ := shear_sq_bound ha hc
  have k : Tendsto (fun h : ℝ => h*A/2*(2*h)+(2*h)^2*(h^2*B)/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun h : ℝ => h*A/2*(2*h)+(2*h)^2*(h^2*B)/2) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [k.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)), self_mem_nhdsWithin]
    with h hsmall hh
  have h0 : 0 < h := hh
  intro s hs l hl
  have sm : ContDiff ℝ 2 (baseGraph g h C) := contDiff_const.mul cf
  have hz : 0 < s.2 := hs
  have p : pd 1 (baseGraph g h C) s / (2*s.2) = -h * (pd 1 (ext (added g C)) s/s.2)/2 := by
    unfold pd baseGraph
    rw [fderiv_const_mul (cf.differentiable (by norm_num) s)]
    change (-h * fderiv ℝ (ext (added g C)) s (pbasis 1)) / (2*s.2) = _
    ring
  have e : shearSq (baseGraph g h C) s = h^2*shearSq (ext (added g C)) s := by
    have t : shear (baseGraph g h C) s = -h • shear (ext (added g C)) s := shear_smul _ cf _
    simp only [shearSq,t,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [p,det_one_add_shear sm.contDiffAt (baseGraph_expansion hg h C hs),e]
  have i : |(-h * (pd 1 (ext (added g C)) s/s.2)/2)*l| ≤ h*A/2*(2*h) := by
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos h0,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact r s hs
  have j : l^2 * (h^2 * shearSq (ext (added g C)) s) ≤ (2*h)^2*(h^2*B) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (u s hs)) (sq_nonneg h)) (sq_nonneg l) |>.trans
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hl.trans (le_abs_self _))) (by positivity)
  change h*A/2*(2*h)+(2*h)^2*(h^2*B)/2 < 1 at hsmall
  constructor <;> linarith [abs_le.mp i, show 0 ≤ (2*h)^2*(h^2*B)/2 by positivity,
    show 0 ≤ h*A/2*(2*h) by positivity]

def generatorDensity (f l : Plane → ℝ) :=
  areaDensity (fun s => nullPoint f (l s) s)

def mixedGenerators (g : Fin 4 → ℝ → ℝ) (h : ℝ) (C : Finset (Fin 4)) (s : Plane) :=
  let f := baseGraph g h C
  let u := fun t => -h*ext (g 0) t
  let v := fun t => -h*ext (g 1) t
  generatorDensity f u s + generatorDensity f v s -
    generatorDensity f (u+v) s - generatorDensity f 0 s

theorem generator_formula (hg : Teeth g) (C : Finset (Fin 4)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ upper, mixedGenerators g h C s =
      h^2 * (ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h C) s / s.2^2) := by
  filter_upwards [gen_safe hg C,self_mem_nhdsWithin] with h safe hh
  have h0 : 0 < h := hh
  intro s hs
  let f := baseGraph g h C
  let l := fun i t => -h*ext (g i) t
  have hf : ContDiff ℝ 2 f :=
    contDiff_const.mul (ext_contDiff (added_smooth hg C) (added_compact hg C))
  have dl (i) : DifferentiableAt ℝ (l i) s :=
    (contDiff_const.mul (ext_contDiff (hg.smooth i) (hg.compact i))).differentiable (by norm_num) s
  have b (i) : |l i s| ≤ h := by
    unfold l
    rw [abs_mul,abs_neg,abs_of_pos h0,abs_of_nonneg (ext_nonneg (hg.nonneg i) s)]
    exact mul_le_of_le_one_right h0.le (hg.ext_le i s)
  have e (u : Plane → ℝ) (du : DifferentiableAt ℝ u s) (bu : |u s| ≤ 2*h) :
      generatorDensity f u s = (1 + u s • shear f s).det / s.2^2 := by
    have T := safe s hs _ bu
    rw [generatorDensity,areaDensity_nullDeform hf.contDiffAt du hs T.1.ne',abs_of_pos T.2]
  change generatorDensity f (l 0) s + generatorDensity f (l 1) s -
    generatorDensity f (l 0 + l 1) s - generatorDensity f 0 s = _
  rw [e _ (dl 0) (by linarith [b 0]),e _ (dl 1) (by linarith [b 1]),
    e _ ((dl 0).add (dl 1)) ((abs_add_le (l 0 s) (l 1 s)).trans (by linarith [b 0,b 1])),
    e 0 (differentiableAt_const _) (by simp; linarith),
    Pi.add_apply,Pi.zero_apply,← add_div,← sub_div,← sub_div,
    mixed_difference hf.contDiffAt (baseGraph_expansion hg h C hs)]
  unfold l f
  ring

/-- A cut in generator coordinates, used only for the intermediate integral. -/
def generatorBox (ε : ℝ) : Set Plane :=
  {s | ε ≤ s.2 ∧ s.2 ≤ 1/ε ∧ |s.1| ≤ 1/ε}

def mixedIntegral (g : Fin 4 → ℝ → ℝ) (h : ℝ) (C : Finset (Fin 4)) (ε : ℝ) :=
  ∫ s in upper, (generatorBox ε).indicator (mixedGenerators g h C) s

lemma generator_exhaust {F : Plane → ℝ} (hi : IntegrableOn F upper) :
    Tendsto (fun ε => ∫ s in upper, (generatorBox ε).indicator F s) (𝓝[>] 0)
      (𝓝 (∫ s in upper, F s)) := by
  have m (ε) : MeasurableSet (generatorBox ε) :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le measurable_fst.abs measurable_const))
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖F s‖)
    (.of_forall fun ε => hi.aestronglyMeasurable.indicator (m ε))
    (.of_forall fun ε => .of_forall fun s => ?_) hi.norm ?_
  · by_cases h : s ∈ generatorBox ε <;> simp [h]
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  have h : 0 < s.2 := hs
  have T : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  apply tendsto_const_nhds.congr'
  filter_upwards [T.eventually (eventually_ge_atTop s.2), T.eventually (eventually_ge_atTop |s.1|),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h)] with ε e f g
  exact (indicator_of_mem (show s ∈ generatorBox ε from ⟨le_of_lt g,e,f⟩) F).symm

theorem generator_limit (hg : Teeth g) (C : Finset (Fin 4)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Tendsto (mixedIntegral g h C) (𝓝[>] 0)
      (𝓝 (h^2 * ∫ s in upper, ext (g 0) s * ext (g 1) s *
        shearSq (baseGraph g h C) s / s.2^2)) := by
  filter_upwards [generator_formula hg C] with h formula
  have H := (overlap_proof hg h C).const_mul (h^2)
  rw [← integral_const_mul]
  refine (generator_exhaust H).congr' (.of_forall fun ε => ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  by_cases t : s ∈ generatorBox ε
  · simp only [indicator_of_mem t, formula s hs]
  simp only [indicator_of_notMem t]

end CleanHRT
