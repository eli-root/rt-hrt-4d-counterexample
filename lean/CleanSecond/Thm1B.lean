import CleanSecond.Iface
import CleanExist.Areas

/-! Piece F2, part B: the box, the areas as integrals, and the divergence-free fluxes. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace F2
open Slope

/-! ### The box -/

lemma box_sub {ε : ℝ} (hε : 0 < ε) : generatorBox ε ⊆ upper := fun _ hs => hε.trans_le hs.1

lemma box_compact (ε : ℝ) : IsCompact (generatorBox ε) := by
  have e : generatorBox ε = Icc (-(1 / ε)) (1 / ε) ×ˢ Icc ε (1 / ε) := by
    ext s
    simp only [generatorBox, Set.mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    tauto
  rw [e]
  exact isCompact_Icc.prod isCompact_Icc

lemma box_meas (ε : ℝ) : MeasurableSet (generatorBox ε) := (box_compact ε).isClosed.measurableSet

lemma box_int {F : Plane → ℝ} (hF : ContinuousOn F upper) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn F (generatorBox ε) :=
  (hF.mono (box_sub hε)).integrableOn_compact (box_compact ε)

lemma box_mono {F G : Plane → ℝ} (hF : ContinuousOn F upper) (hG : ContinuousOn G upper)
    (h : ∀ s ∈ upper, F s ≤ G s) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in generatorBox ε, F s ≤ ∫ s in generatorBox ε, G s :=
  setIntegral_mono_on (box_int hF hε) (box_int hG hε) (box_meas ε) fun s hs => h s (box_sub hε hs)

lemma rho4_cont : Continuous fun s => (rho s ^ 4)⁻¹ :=
  (rho_continuous.pow 4).inv₀ fun s =>
    (pow_pos (show 0 < rho s by unfold rho; positivity) 4).ne'

lemma box_rho4 (ε : ℝ) : ∫ s in generatorBox ε, (rho s ^ 4)⁻¹ ≤ ∫ s, (rho s ^ 4)⁻¹ :=
  setIntegral_le_integral rho4_int (.of_forall fun s => by unfold rho; positivity)

/-! ### Slopes -/

lemma grad_comp {f : Plane → Plane} {s : Plane} (hf : DifferentiableAt ℝ f s) :
    grad f s 0 = pd 0 (fu f) s ∧ grad f s 1 = pd 0 (fv f) s ∧
    grad f s 2 = pd 1 (fu f) s ∧ grad f s 3 = pd 1 (fv f) s := by
  have hu (i) : (col f i s).1 = pd i (fu f) s := by
    unfold pd fu col; rw [(hf.hasFDerivAt.fst).fderiv]; rfl
  have hv (i) : (col f i s).2 = pd i (fv f) s := by
    unfold pd fv col; rw [(hf.hasFDerivAt.snd).fderiv]; rfl
  exact ⟨hu 0, hv 0, hu 1, hv 1⟩

lemma grad_cont {f : Plane → Plane} (hf : ∀ s ∈ upper, ContDiffAt ℝ 1 f s) (i) :
    ContinuousOn (fun s => grad f s i) upper := by
  have c (j) : ContinuousOn (col f j) upper := fun s hs =>
    (((hf s hs).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
  fin_cases i
  · exact (c 0).fst
  · exact (c 0).snd
  · exact (c 1).fst
  · exact (c 1).snd

lemma sq_ne {s : Plane} (hs : s ∈ upper) : s.2 ^ 2 ≠ 0 := by
  have hz : 0 < s.2 := hs
  positivity

lemma div_cont {F : Plane → ℝ} (hF : ContinuousOn F upper) :
    ContinuousOn (fun s => F s / s.2 ^ 2) upper :=
  hF.div (by fun_prop) fun _ hs => sq_ne hs

lemma area_cont {f : Plane → Plane} (hf : ∀ s ∈ upper, ContDiffAt ℝ 1 f s) :
    ContinuousOn (fun s => area (grad f s)) upper := by
  have a : Continuous area := by unfold area G cr; fun_prop
  exact a.comp_continuousOn (continuousOn_pi.2 fun i => grad_cont hf i)

/-- The cutoff area of a graph over the half-plane, as an integral over the box. -/
lemma area_box {f : Plane → Plane} (hf : ∀ s ∈ upper, ContDiffAt ℝ 1 f s) {ε : ℝ} (hε : 0 < ε) :
    (graphSurface f).area ε
      = ENNReal.ofReal (∫ s in generatorBox ε, area (grad f s) / s.2 ^ 2) := by
  have e : upper ∩ graphMap f ⁻¹' cutoffBox ε = generatorBox ε := by
    ext s
    simp only [mem_inter_iff, mem_preimage, cutoffBox, graphMap, ofUV, generatorBox,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩; simpa using h
    · intro h; exact ⟨hε.trans_le h.1, by simpa using h⟩
  rw [area_graph, e, ofReal_integral_eq_lintegral_ofReal (box_int (div_cont (area_cont hf)) hε)
    (.of_forall fun s => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  refine setLIntegral_congr_fun (box_meas ε) fun s hs => ?_
  have hs' := box_sub hε hs
  exact congrArg ENNReal.ofReal (area_match ((hf s hs').differentiableAt (by norm_num)) hs')

/-! ### Fluxes -/

lemma pd_const_mul {F : Plane → ℝ} {s : Plane} (hF : DifferentiableAt ℝ F s) (c : ℝ) (i) :
    pd i (fun s => c * F s) s = c * pd i F s := by
  unfold pd; rw [fderiv_const_mul hF]; rfl

lemma pd_sub {F G : Plane → ℝ} {s : Plane} (hF : DifferentiableAt ℝ F s)
    (hG : DifferentiableAt ℝ G s) (i) : pd i (fun s => F s - G s) s = pd i F s - pd i G s := by
  unfold pd; rw [fderiv_fun_sub hF hG]; rfl

lemma div_sub {Y Z Y' Z' : Plane → ℝ} {s : Plane} (h1 : ContDiffAt ℝ 1 Y s)
    (h2 : ContDiffAt ℝ 1 Z s) (h3 : ContDiffAt ℝ 1 Y' s) (h4 : ContDiffAt ℝ 1 Z' s)
    (e : fluxDiv Y Z s = 0) (e' : fluxDiv Y' Z' s = 0) :
    fluxDiv (fun s => Y s - Y' s) (fun s => Z s - Z' s) s = 0 := by
  have d {F : Plane → ℝ} (h : ContDiffAt ℝ 1 F s) := h.differentiableAt (by norm_num)
  unfold fluxDiv at *
  rw [pd_sub (d h1) (d h3), pd_sub (d h2) (d h4)]
  linarith

variable {g : Fin 4 → ℝ → ℝ} {h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane}

/-- The flux of an extremal graph is regular and divergence free. -/
lemma good_flux (hf : GoodGraph g h τ I f) :
    (∀ i, ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => flux (grad f s) i / s.2 ^ 2) s) ∧
    (∀ s ∈ upper, fluxDiv (fun s => flux (grad f s) 0 / s.2 ^ 2)
      (fun s => flux (grad f s) 2 / s.2 ^ 2) s = 0) ∧
    (∀ s ∈ upper, fluxDiv (fun s => flux (grad f s) 1 / s.2 ^ 2)
      (fun s => flux (grad f s) 3 / s.2 ^ 2) s = 0) := by
  have e0 : (fun s => flux (grad f s) 0 / s.2 ^ 2) = fun s => -2 * Jy (0, 1) f s :=
    funext fun s => ((current_J _ _ _ _ _).1).symm
  have e2 : (fun s => flux (grad f s) 2 / s.2 ^ 2) = fun s => -2 * Jz (0, 1) f s :=
    funext fun s => ((current_J _ _ _ _ _).1).symm
  have e1 : (fun s => flux (grad f s) 1 / s.2 ^ 2) = fun s => -2 * Jy (1, 0) f s :=
    funext fun s => ((current_J _ _ _ _ _).2).symm
  have e3 : (fun s => flux (grad f s) 3 / s.2 ^ 2) = fun s => -2 * Jz (1, 0) f s :=
    funext fun s => ((current_J _ _ _ _ _).2).symm
  have dv (d : Plane) (s) (hs : s ∈ upper) :
      fluxDiv (fun s => -2 * Jy d f s) (fun s => -2 * Jz d f s) s = 0 := by
    have h1 := ((hf.currents d).1 s hs).differentiableAt (by norm_num)
    have h2 := ((hf.currents d).2 s hs).differentiableAt (by norm_num)
    have h3 := hf.euler d s hs
    unfold fluxDiv at *
    rw [pd_const_mul h1, pd_const_mul h2]
    linarith
  refine ⟨fun i s hs => ?_, fun s hs => by rw [e0, e2]; exact dv _ s hs,
    fun s hs => by rw [e1, e3]; exact dv _ s hs⟩
  fin_cases i
  · exact e0 ▸ contDiffAt_const.mul ((hf.currents (0, 1)).1 s hs)
  · exact e1 ▸ contDiffAt_const.mul ((hf.currents (1, 0)).1 s hs)
  · exact e2 ▸ contDiffAt_const.mul ((hf.currents (0, 1)).2 s hs)
  · exact e3 ▸ contDiffAt_const.mul ((hf.currents (1, 0)).2 s hs)

lemma pd_cd {a : Plane → ℝ} (ha : ContDiff ℝ 2 a) (i) : ContDiff ℝ 1 (pd i a) :=
  (ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma lin_reg {a : Plane → ℝ} (ha : ContDiff ℝ 2 a) (i) {s : Plane} (hs : s ∈ upper) :
    ContDiffAt ℝ 1 (fun s => pd i a s / s.2 ^ 2) s :=
  (pd_cd ha i).contDiffAt.div (contDiffAt_snd.pow 2) (sq_ne hs)

/-- The flux of a solution of the linear equation is divergence free. -/
lemma lin_div {a : Plane → ℝ} (ha : ContDiff ℝ 2 a) {s : Plane} (hs : s ∈ upper)
    (h0 : (shear a s).trace = 0) :
    fluxDiv (fun s => pd 0 a s / s.2 ^ 2) (fun s => pd 1 a s / s.2 ^ 2) s = 0 := by
  have hz : 0 < s.2 := hs
  have dinv : HasFDerivAt (fun s : Plane => (s.2 ^ 2)⁻¹)
      ((-(2 * s.2) / (s.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) s := by
    have h1 : HasDerivAt (fun z : ℝ => (z ^ 2)⁻¹) (-(2 * s.2) / (s.2 ^ 2) ^ 2) s.2 := by
      simpa using (hasDerivAt_pow 2 s.2).fun_inv (pow_ne_zero 2 hz.ne')
    exact h1.comp_hasFDerivAt s hasFDerivAt_snd
  have key (F : Plane → ℝ) (hF : DifferentiableAt ℝ F s) (i) :
      pd i (fun s => F s / s.2 ^ 2) s
        = F s * (-(2 * s.2) / (s.2 ^ 2) ^ 2 * (pbasis i).2) + (s.2 ^ 2)⁻¹ * pd i F s := by
    simp only [div_eq_mul_inv]
    unfold pd
    rw [(hF.hasFDerivAt.fun_mul dinv).fderiv]
    simp [div_eq_mul_inv]
  have d (i) := pd_differentiable (s := s) ha.contDiffAt i
  rw [shear_trace] at h0
  unfold fluxDiv
  rw [key _ (d 0), key _ (d 1)]
  have h1 : pd 0 (pd 0 a) s + pd 1 (pd 1 a) s = 2 * pd 1 a s / s.2 := by linarith
  have e : pd 0 a s * (-(2 * s.2) / (s.2 ^ 2) ^ 2 * (pbasis 0).2) + (s.2 ^ 2)⁻¹ * pd 0 (pd 0 a) s
      + (pd 1 a s * (-(2 * s.2) / (s.2 ^ 2) ^ 2 * (pbasis 1).2) + (s.2 ^ 2)⁻¹ * pd 1 (pd 1 a) s)
      = (s.2 ^ 2)⁻¹ * (pd 0 (pd 0 a) s + pd 1 (pd 1 a) s)
        + pd 1 a s * (-(2 * s.2) / (s.2 ^ 2) ^ 2) := by
    simp [pbasis]; ring
  rw [e, h1]
  field_simp
  ring

/-- The first-order solution at tilt zero. -/
lemma lin_zero (hg : Teeth g) (h : ℝ) (I : Finset (Fin 4)) :
    (ContDiff ℝ 2 (fu (linear g h 0 I)) ∧ ContDiff ℝ 2 (fv (linear g h 0 I))) ∧
    ∀ s ∈ upper, (shear (fu (linear g h 0 I)) s).trace = 0 ∧
      (shear (fv (linear g h 0 I)) s).trace = 0 := by
  have rs : ContDiff ℝ ∞ (removed g I) := by
    unfold removed; exact ContDiff.sum fun i _ => hg.smooth i
  have rc : HasCompactSupport (removed g I) := by
    rw [funext (rem_eq g I)]
    split_ifs <;> try simp
    all_goals first | exact hg.compact _ | exact HasCompactSupport.zero |
      exact (hg.compact 0).add (hg.compact 1)
  have eu : fu (linear g h 0 I) = fun s => -h * ext (added g I) s := by
    funext s; simp [fu, linear]
  have ev : fv (linear g h 0 I) = fun s => -h * ext (removed g I) s := by
    funext s; simp [fv, linear]
  have t {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {s : Plane}
      (hs : s ∈ upper) : (shear (fun s => -h * ext a s) s).trace = 0 := by
    rw [shear_smul (-h) (ext_contDiff ha hc) s, Matrix.trace_smul, shear_trace,
      ext_pde ha hc (ne_of_gt hs)]
    simp
  rw [eu, ev]
  exact ⟨⟨contDiff_const.mul (ext_contDiff (added_smooth hg I) (added_compact hg I)),
    contDiff_const.mul (ext_contDiff rs rc)⟩,
    fun s hs => ⟨t (added_smooth hg I) (added_compact hg I) hs, t rs rc hs⟩⟩

end F2
end CleanHRT
