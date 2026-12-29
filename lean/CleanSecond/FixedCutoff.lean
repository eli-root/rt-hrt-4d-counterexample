import CleanHRT.Statement

/-! The last paragraph of the notes, read at a fixed cutoff: each of the regulated areas is continuous
in the tilt at zero tilt, so the violation at zero tilt survives. The main theorem needs more, a tilt that
works for every small cutoff; that is `violation_tilted`. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT
open Slope TiltAux FluxAux

/-- **Each regulated area is continuous in the tilt**, at fixed small height and any fixed cutoff `ε > 0`. -/
theorem area_continuous_in_tilt {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0:ℝ) h₁, ∀ I : Finset (Fin 4), ∀ ε > 0, ∀ S₀ : Surface, ∀ S : ℝ → Surface,
      IsCandidate (edge g h 0 I) S₀ → (∀ τ ∈ Ioc (0:ℝ) 1, IsCandidate (edge g h τ I) (S τ)) →
      S₀.area ε ≠ ⊤ ∧ (∀ τ ∈ Ioc (0:ℝ) 1, (S τ).area ε ≠ ⊤) ∧
      Tendsto (fun τ => ((S τ).area ε).toReal) (𝓝[>] 0) (𝓝 (S₀.area ε).toReal) := by
  obtain ⟨_, _, L⟩ := linBounds g hg
  obtain ⟨C, -, R₀, a, a0, G⟩ := graphData hg L
  obtain ⟨b, b0, T⟩ := tiltCont hg
  refine ⟨min a b, lt_min a0 b0, fun h hh I ε h0 S₀ S hS₀ hS => ?_⟩
  obtain ⟨-, G⟩ := G h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have ex : ∀ τ : ℝ, ∃ f : Plane → ℝ × ℝ, τ ∈ Icc (0:ℝ) 1 → FBounds g C h τ I f := by
    intro τ
    by_cases ht : τ ∈ Icc (0:ℝ) 1
    · obtain ⟨f, hf⟩ := (G τ ht I).2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose F hF using ex
  have T := T h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ I F fun τ ht => (hF τ ht).good
  have z01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ev : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with τ a b
    exact ⟨a, le_of_lt b⟩
  have ic {τ : ℝ} (h : τ ∈ Ioc (0:ℝ) 1) : τ ∈ Icc (0:ℝ) 1 := ⟨h.1.le, h.2⟩
  have B τ (ht : τ ∈ Icc (0:ℝ) 1) := area_box (hF τ ht).good.smooth h0
  have m : MeasurableSet (generatorBox ε) := (box_compact ε).measurableSet
  refine ⟨by rw [(hF 0 z01).area S₀ hS₀]; exact (B 0 z01).1,
    fun τ ht => by rw [(hF τ (ic ht)).area _ (hS τ ht)]; exact (B τ (ic ht)).1, ?_⟩
  rw [(hF 0 z01).area S₀ hS₀, (B 0 z01).2]
  have key : Tendsto (fun τ => ∫ s in generatorBox ε, area (grad (F τ) s)/s.2^2) (𝓝[>] 0)
      (𝓝 (∫ s in generatorBox ε, area (grad (F 0) s)/s.2^2)) := by
    have mz : ContinuousOn (fun s : Plane => 102/100/s.2^2) upper := fun s hs =>
      (ContinuousAt.div continuousAt_const (continuousAt_snd.pow 2)
        (pow_ne_zero 2 (ne_of_gt hs))).continuousWithinAt
    refine tendsto_integral_filter_of_dominated_convergence (fun s => 102/100/s.2^2) ?_ ?_
      (box_integrable h0 mz) ?_
    · filter_upwards [ev] with τ ht
      exact (box_integrable h0 (over_z (area_cont.comp_continuousOn
        (grad_cont (hF τ (ic ht)).good.smooth)))).aestronglyMeasurable
    · filter_upwards [ev] with τ ht
      filter_upwards [ae_restrict_mem m] with s hs
      have hu := box_upper h0 hs
      have b := (grad_small ((hF τ (ic ht)).good.slope s hu)).G_bounds
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg s.2)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      unfold area
      rw [abs_of_nonneg (by linarith [b.1])]
      exact b.2.1
    filter_upwards [ae_restrict_mem m] with s hs
    have hu := box_upper h0 hs
    have df : ∀ τ ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (F τ) s := fun τ ht =>
      ((hF τ ht).good.smooth.contDiffAt (isOpen_upper.mem_nhds hu)).differentiableAt (by norm_num)
    have t1 : Tendsto (fun τ => grad (F τ) s) (𝓝[>] 0) (𝓝 (grad (F 0) s)) := by
      rw [grad_pd (df 0 z01)]
      have : Tendsto (fun τ => (![pd 0 (fu (F τ)) s, pd 0 (fv (F τ)) s, pd 1 (fu (F τ)) s,
          pd 1 (fv (F τ)) s] : X)) (𝓝[>] 0) (𝓝 ![pd 0 (fu (F 0)) s, pd 0 (fv (F 0)) s,
          pd 1 (fu (F 0)) s, pd 1 (fv (F 0)) s]) := by
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · exact (T s hu 0).1
        · exact (T s hu 0).2
        · exact (T s hu 1).1
        · exact (T s hu 1).2
      refine this.congr' ?_
      filter_upwards [ev] with τ ht
      exact (grad_pd (df τ (ic ht))).symm
    exact ((area_cont.tendsto _).comp t1).div_const _
  refine key.congr' ?_
  filter_upwards [ev] with τ ht
  rw [(hF τ (ic ht)).area _ (hS τ ht), (B τ (ic ht)).2]

end CleanHRT
#print axioms CleanHRT.area_continuous_in_tilt
