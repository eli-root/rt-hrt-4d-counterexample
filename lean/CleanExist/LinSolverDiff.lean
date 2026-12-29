import CleanHRT.Defs

/-!
# Differentiation under the frequency integral, and `C²` from continuous partials

Nothing here mentions the space `EE`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT.LinS

theorem norm_osc (k y : ℝ) : ‖Complex.exp (Complex.I * k * y)‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem osc_meas (y : ℝ) :
    AEStronglyMeasurable (fun k : ℝ => Complex.exp (Complex.I * k * y)) (volume : Measure ℝ) :=
  (by fun_prop : Continuous fun k : ℝ => Complex.exp (Complex.I * k * y)).aestronglyMeasurable

/-- `∫ e^{iky} φ_k(z) dk`. -/
def osc (φ : ℝ → ℝ → ℂ) (s : Plane) : ℂ := ∫ k : ℝ, Complex.exp (Complex.I * k * s.1) * φ k s.2

theorem norm_osc_le {φ : ℝ → ℝ → ℂ} {b : ℝ → ℝ} {s : Plane} (hbi : Integrable b volume)
    (hb : ∀ᵐ k : ℝ, ‖φ k s.2‖ ≤ b k) : ‖osc φ s‖ ≤ ∫ k, b k := by
  refine norm_integral_le_of_norm_le hbi ?_
  filter_upwards [hb] with k hk
  rwa [norm_mul, norm_osc, one_mul]

/-- Differentiation in `z`. -/
theorem osc_hasDerivAt_z {φ ψ : ℝ → ℝ → ℂ} {b : ℝ → ℝ} (hbi : Integrable b volume)
    (hφm : ∀ z > 0, AEStronglyMeasurable (fun k => φ k z) volume)
    (hφi : ∀ z > 0, Integrable (fun k => φ k z) volume)
    (hψm : ∀ z > 0, AEStronglyMeasurable (fun k => ψ k z) volume)
    (hb : ∀ᵐ k : ℝ, ∀ z > 0, ‖ψ k z‖ ≤ b k)
    (hd : ∀ᵐ k : ℝ, ∀ z > 0, HasDerivAt (φ k) (ψ k z) z) (s : Plane) (hs : 0 < s.2) :
    HasDerivAt (fun z => osc φ (s.1, z)) (osc ψ s) s.2 := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z k => Complex.exp (Complex.I * k * s.1) * φ k z)
    (F' := fun z k => Complex.exp (Complex.I * k * s.1) * ψ k z) (bound := b)
    (Ioi_mem_nhds hs) ?_ ?_ ?_ ?_ hbi ?_).2
  · filter_upwards [Ioi_mem_nhds hs] with z hz
    exact (osc_meas _).mul (hφm z hz)
  · exact (hφi _ hs).bdd_mul (osc_meas _) (Eventually.of_forall fun k => (norm_osc k s.1).le)
  · exact (osc_meas _).mul (hψm _ hs)
  · filter_upwards [hb] with k hk z hz
    rw [norm_mul, norm_osc, one_mul]; exact hk z hz
  · filter_upwards [hd] with k hk z hz
    exact (hk z hz).const_mul _

/-- Differentiation in `y`. -/
theorem osc_hasDerivAt_y {φ ψ : ℝ → ℝ → ℂ} {b : ℝ → ℝ} (hbi : Integrable b volume)
    (hφi : ∀ z > 0, Integrable (fun k => φ k z) volume)
    (hψ : ∀ᵐ k : ℝ, ∀ z > 0, ψ k z = Complex.I * k * φ k z)
    (hψm : ∀ z > 0, AEStronglyMeasurable (fun k => ψ k z) volume)
    (hb : ∀ᵐ k : ℝ, ∀ z > 0, ‖ψ k z‖ ≤ b k) (s : Plane) (hs : 0 < s.2) :
    HasDerivAt (fun y => osc φ (y, s.2)) (osc ψ s) s.1 := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (y : ℝ) k => Complex.exp (Complex.I * k * y) * φ k s.2)
    (F' := fun (y : ℝ) k => Complex.exp (Complex.I * k * y) * ψ k s.2) (bound := b)
    univ_mem ?_ ?_ ?_ ?_ hbi ?_).2
  · exact Eventually.of_forall fun y => (osc_meas _).mul (hφi _ hs).aestronglyMeasurable
  · exact (hφi _ hs).bdd_mul (osc_meas _) (Eventually.of_forall fun k => (norm_osc k s.1).le)
  · exact (osc_meas _).mul (hψm _ hs)
  · filter_upwards [hb] with k hk y _
    rw [norm_mul, norm_osc, one_mul]; exact hk _ hs
  · filter_upwards [hψ] with k hk y _
    rw [hk _ hs]
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * k * (y : ℂ)) (Complex.I * k) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * k)
    convert! (h1.cexp).mul_const (φ k s.2) using 1
    ring

/-- Joint continuity. -/
theorem osc_continuousOn {φ : ℝ → ℝ → ℂ} {b : ℝ → ℝ} (hbi : Integrable b volume)
    (hφm : ∀ z > 0, AEStronglyMeasurable (fun k => φ k z) volume)
    (hb : ∀ᵐ k : ℝ, ∀ z > 0, ‖φ k z‖ ≤ b k)
    (hc : ∀ᵐ k : ℝ, ContinuousOn (φ k) (Ioi 0)) : ContinuousOn (osc φ) upper := by
  refine continuousOn_of_dominated (bound := b) ?_ ?_ hbi ?_
  · intro s hs; exact (osc_meas _).mul (hφm _ hs)
  · intro s hs
    filter_upwards [hb] with k hk
    rw [norm_mul, norm_osc, one_mul]; exact hk _ hs
  · filter_upwards [hc] with k hk
    exact ContinuousOn.mul (by fun_prop) (hk.comp (by fun_prop) fun s hs => hs)

/-! ### Real functions with continuous partial derivatives -/

theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_snd

/-- `w` has partials `wy`, `wz` on the half-plane. -/
structure Partials (w wy wz : Plane → ℝ) : Prop where
  y : ∀ s ∈ upper, HasDerivAt (fun y => w (y, s.2)) (wy s) s.1
  z : ∀ s ∈ upper, HasDerivAt (fun z => w (s.1, z)) (wz s) s.2

namespace Partials
variable {w wy wz : Plane → ℝ}

theorem hasFDerivAt (h : Partials w wy wz) (hy : ContinuousOn wy upper)
    (hz : ContinuousOn wz upper) (s : Plane) (hs : s ∈ upper) :
    HasFDerivAt w (wy s • ContinuousLinearMap.fst ℝ ℝ ℝ + wz s • ContinuousLinearMap.snd ℝ ℝ ℝ) s := by
  have hn := isOpen_upper.mem_nhds hs
  have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := s) (f := fun y z => w (y, z))
    (f₁ := fun y z => ContinuousLinearMap.toSpanSingleton ℝ (wy (y, z)))
    (f₂ := fun y z => ContinuousLinearMap.toSpanSingleton ℝ (wz (y, z)))
    (by filter_upwards [hn] with v hv; exact (h.y v hv).hasFDerivAt)
    (by filter_upwards [hn] with v hv; exact (h.z v hv).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (hy.continuousAt hn))
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (hz.continuousAt hn))
  refine HasFDerivAt.congr_fderiv (f := w) key.hasFDerivAt ?_
  ext <;> simp [Function.HasUncurry.uncurry]

theorem pd_eq (h : Partials w wy wz) (hy : ContinuousOn wy upper) (hz : ContinuousOn wz upper)
    (s : Plane) (hs : s ∈ upper) : pd 0 w s = wy s ∧ pd 1 w s = wz s := by
  rw [pd, pd, (h.hasFDerivAt hy hz s hs).fderiv]
  simp [pbasis]

theorem contDiffOn_succ (h : Partials w wy wz) (n : ℕ) (hy : ContDiffOn ℝ n wy upper)
    (hz : ContDiffOn ℝ n wz upper) : ContDiffOn ℝ (n + 1) w upper := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upper]
  have hf := h.hasFDerivAt hy.continuousOn hz.continuousOn
  refine ⟨fun s hs => (hf s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ fun s hs => (hf s hs).fderiv
  exact (hy.smul contDiffOn_const).add (hz.smul contDiffOn_const)

theorem congr (h : Partials w wy wz) {w' : Plane → ℝ} (e : ∀ s ∈ upper, w' s = w s) :
    Partials w' wy wz where
  y s hs := (h.y s hs).congr_of_eventuallyEq (Eventually.of_forall fun y => e (y, s.2) hs)
  z s hs := (h.z s hs).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < s.2 from hs)] with z hz using e (s.1, z) hz)

end Partials

/-- First and second partials in one statement. -/
theorem c2_of_partials {w wy wz wyy wyz wzy wzz : Plane → ℝ} (h : Partials w wy wz)
    (h1 : Partials wy wyy wzy) (h2 : Partials wz wyz wzz) (hy : ContinuousOn wy upper)
    (hz : ContinuousOn wz upper) (hyy : ContinuousOn wyy upper) (hyz : ContinuousOn wyz upper)
    (hzy : ContinuousOn wzy upper) (hzz : ContinuousOn wzz upper) :
    ContDiffOn ℝ 2 w upper ∧ ∀ s ∈ upper, pd 0 w s = wy s ∧ pd 1 w s = wz s ∧
      pd 0 (pd 0 w) s = wyy s ∧ pd 0 (pd 1 w) s = wyz s ∧ pd 1 (pd 0 w) s = wzy s ∧
      pd 1 (pd 1 w) s = wzz s := by
  constructor
  · have := h.contDiffOn_succ 1 (by simpa using h1.contDiffOn_succ 0 (contDiffOn_zero.2 hyy) (contDiffOn_zero.2 hzy))
      (by simpa using h2.contDiffOn_succ 0 (contDiffOn_zero.2 hyz) (contDiffOn_zero.2 hzz))
    norm_num at this
    exact this
  · intro s hs
    have e1 := (h1.congr fun s hs => (h.pd_eq hy hz s hs).1).pd_eq hyy hzy s hs
    have e2 := (h2.congr fun s hs => (h.pd_eq hy hz s hs).2).pd_eq hyz hzz s hs
    exact ⟨(h.pd_eq hy hz s hs).1, (h.pd_eq hy hz s hs).2, e1.1, e2.1, e1.2, e2.2⟩

/-- Real parts. -/
theorem partials_re {u uy uz : Plane → ℂ}
    (hy : ∀ s ∈ upper, HasDerivAt (fun y => u (y, s.2)) (uy s) s.1)
    (hz : ∀ s ∈ upper, HasDerivAt (fun z => u (s.1, z)) (uz s) s.2) :
    Partials (fun s => (u s).re) (fun s => (uy s).re) (fun s => (uz s).re) where
  y s hs := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s.1 (hy s hs)
  z s hs := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s.2 (hz s hs)

end CleanHRT.LinS
