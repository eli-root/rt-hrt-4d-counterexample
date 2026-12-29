import Mathlib

/-!
# Operator-valued multipliers on `L¹(ℝ; E)`

`E` is any complex Banach space (no separability). A bounded family `S k : E →L[ℂ] E` that is
norm-continuous off `k = 0` acts on `L¹(ℝ; E)`.
-/

open MeasureTheory Filter Topology Set

noncomputable section
namespace CleanHRT.LinS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Continuity off a point gives a.e. strong measurability, also for nonseparable targets. -/
theorem aesm_of_continuousAt_ne {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {S : ℝ → X}
    (h : ∀ k, k ≠ 0 → ContinuousAt S k) : AEStronglyMeasurable S (volume : Measure ℝ) := by
  have h1 : ContinuousOn S ({0}ᶜ : Set ℝ) := fun k hk => (h k hk).continuousWithinAt
  have h2 := h1.aestronglyMeasurable (μ := (volume : Measure ℝ)) (measurableSet_singleton 0).compl
  rwa [Measure.restrict_eq_self_of_ae_mem] at h2
  simp [ae_iff]

theorem aesm_apply {S : ℝ → E →L[ℂ] E} (hS : AEStronglyMeasurable S (volume : Measure ℝ))
    {g : ℝ → E} (hg : AEStronglyMeasurable g (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun k => S k (g k)) (volume : Measure ℝ) :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable₂ hS hg

theorem memLp_apply {S : ℝ → E →L[ℂ] E} (hS : AEStronglyMeasurable S (volume : Measure ℝ))
    {C : ℝ} (hC : ∀ k, ‖S k‖ ≤ C) (g : Lp E 1 (volume : Measure ℝ)) :
    MemLp (fun k => S k (g k)) 1 (volume : Measure ℝ) :=
  (Lp.memLp g).of_le_mul (c := C) (aesm_apply hS (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun k => (S k).le_of_opNorm_le (hC k) _)

/-- The multiplier operator. -/
def mult (S : ℝ → E →L[ℂ] E) (hS : AEStronglyMeasurable S (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ k, ‖S k‖ ≤ C) :
    Lp E 1 (volume : Measure ℝ) →L[ℂ] Lp E 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_apply hS hC g).toLp _
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [(memLp_apply hS hC (g + h)).coeFn_toLp, (memLp_apply hS hC g).coeFn_toLp,
          (memLp_apply hS hC h).coeFn_toLp, Lp.coeFn_add g h,
          Lp.coeFn_add ((memLp_apply hS hC g).toLp _) ((memLp_apply hS hC h).toLp _)]
          with k h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [(memLp_apply hS hC (c • g)).coeFn_toLp, (memLp_apply hS hC g).coeFn_toLp,
          Lp.coeFn_smul c g, Lp.coeFn_smul c ((memLp_apply hS hC g).toLp _)]
          with k h1 h2 h4 h5
        rw [h1, RingHom.id_apply, h5, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul] }
    C (by
      intro g
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_apply hS hC g).coeFn_toLp] with k h1
      have := (S k).le_of_opNorm_le (hC k) (g k)
      rwa [← h1] at this)

theorem mult_coe (S : ℝ → E →L[ℂ] E) (hS : AEStronglyMeasurable S (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ k, ‖S k‖ ≤ C) (g : Lp E 1 (volume : Measure ℝ)) :
    ∀ᵐ k : ℝ, (mult S hS C hC g) k = S k (g k) :=
  (memLp_apply hS hC g).coeFn_toLp

/-- A resolvent identity with locally bounded norms gives norm continuity on `(0,∞)`. -/
theorem continuousAt_of_resolvent {R P : ℝ → E →L[ℂ] E} {b : ℝ → ℝ}
    (hb : ∀ κ > 0, ContinuousAt b κ) (hR : ∀ κ > 0, ‖R κ‖ ≤ b κ)
    (h : ∀ κ > 0, ∀ l > 0, R κ - R l = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) • (R κ).comp (P l))
    {l : ℝ} (hl : 0 < l) : ContinuousAt R l := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun κ => |κ ^ 2 - l ^ 2| * (b κ * ‖P l‖)) (𝓝 l)
      (𝓝 (|l ^ 2 - l ^ 2| * (b l * ‖P l‖))) := by
    have h2 : ContinuousAt (fun κ : ℝ => |κ ^ 2 - l ^ 2|) l := by fun_prop
    exact h2.tendsto.mul ((hb l hl).tendsto.mul tendsto_const_nhds)
  rw [sub_self, abs_zero, zero_mul] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [lt_mem_nhds hl] with κ hκ
  rw [h κ hκ l hl, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hR κ hκ)

end CleanHRT.LinS
