import CleanHRT.LinearTilt

/-! Removing the cutoff and taking the tilt to zero, for the linear fields. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.Tilt
open CleanHRT.Slope
variable {g : Fin 4 → ℝ → ℝ}

lemma numerator_cont (hg : Teeth g) (h : ℝ) :
    Continuous (fun p : ℝ × Plane =>
      Delta (fun I => area (grad (linear g h p.1 I) p.2))) := by
  have d i := D_cont (hg.smooth i) (hg.compact i)
  have c (i) : Continuous (fun p : ℝ × Plane => atom h p.1 (fun j => D (g j) p.2) i) := by
    unfold atom
    split_ifs <;> apply continuous_pi <;> intro j <;> fin_cases j <;> simp [V] <;> fun_prop
  have b (I) : Continuous (fun p : ℝ × Plane => grad (linear g h p.1 I) p.2) := by
    simp only [grad_linear hg,pick]
    split_ifs <;> repeat first | exact continuous_const | exact c 0 | exact c 1 | exact c 2 | exact c 3 | apply Continuous.add
  have a : Continuous area := by unfold area G cr; fun_prop
  have t (I) : Continuous (fun p : ℝ × Plane => area (grad (linear g h p.1 I) p.2)) :=
    a.comp (b I)
  unfold Delta
  exact (((((((((t _).add (t _)).add (t _)).add (t _)).add (t _)).sub (t _)).sub (t _)).sub
    (t _)).sub (t _)).sub (t _)

def value (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) := ∫ s in upper, signed g h τ s

/-- Both limits are in the order needed for fixed positive tilt. The cutoff
is removed separately at each tilt, and the signed integral is continuous at 0. -/
theorem linear_tilt (hg : Teeth g) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ τ ∈ Icc (0:ℝ) 1, IntegrableOn (signed g h τ) upper ∧
        Tendsto (fun ε => ∫ s in upper, (generatorBox ε).indicator (signed g h τ) s)
          (𝓝[>] 0) (𝓝 (value g h τ))) ∧
      Tendsto (value g h) (𝓝[>] 0) (𝓝 (value g h 0)) := by
  filter_upwards [signed_dom hg] with h H
  obtain ⟨W,hW,hb⟩ := H
  have m (τ) : AEStronglyMeasurable (signed g h τ) (volume.restrict upper) :=
    (((numerator_cont hg h).comp (continuous_const (y := τ) |>.prodMk continuous_id)).measurable.div
      (measurable_snd.pow_const 2)).aestronglyMeasurable
  have b (τ) (ht : τ ∈ Icc (0:ℝ) 1) : ∀ᵐ s ∂volume.restrict upper, ‖signed g h τ s‖ ≤ W s := by
    filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
    exact hb τ ht s hs
  constructor
  · intro τ ht
    have hi : IntegrableOn (signed g h τ) upper := hW.integrableOn.mono' (m τ) (b τ ht)
    exact ⟨hi,generator_exhaust hi⟩
  refine tendsto_integral_filter_of_dominated_convergence W (.of_forall m) ?_ hW.integrableOn ?_
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with τ ht hu
    exact b τ ⟨le_of_lt ht,le_of_lt hu⟩
  exact .of_forall fun s => ((numerator_cont hg h).comp
    (continuous_id.prodMk (continuous_const (y := s))) |>.div_const (s.2^2)).continuousWithinAt.tendsto

end CleanHRT.Tilt
