import CleanHRT.Generators
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT

def displacedArea (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (ε : ℝ) :=
  ((nullDeform (baseGraph g h I) (affineShift g h I)).area ε).toReal

/-- Geometric condition, proved in `CleanSecond/Mixed.lean`. It concerns only the explicit null surfaces.
The same physical box generally selects different sets of generators. -/
def MixedCutoff (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ C ∈ ({{2},{3},{2,3}} : Finset (Finset (Fin 4))), ∀ᶠ h in 𝓝[>] (0:ℝ),
    Tendsto (fun ε => displacedArea g h (insert 0 C) ε + displacedArea g h (insert 1 C) ε
      - displacedArea g h C ε - ((exactSurface g h ({0,1} ∪ C)).area ε).toReal
      - mixedIntegral g h C ε) (𝓝[>] 0) (𝓝 0)

/-- Transfer from the displaced cutoff to the HRT mixed difference. This reduction
is independent of the open declarations in Statement. -/
theorem mixed_transfer {g : Fin 4 → ℝ → ℝ} (hg : Teeth g)
    (H : Theorem1 g) (cut : MixedCutoff g) : Theorem2 g := by
  intro η hη
  obtain ⟨a,ha,hA⟩ := H (η/4) (by positivity)
  let Cs : Finset (Finset (Fin 4)) := {{2},{3},{2,3}}
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ∈ Cs,
      Tendsto (fun ε => displacedArea g h (insert 0 C) ε + displacedArea g h (insert 1 C) ε
        - displacedArea g h C ε - ((exactSurface g h ({0,1} ∪ C)).area ε).toReal)
        (𝓝[>] 0) (𝓝 (h^2 * ∫ s in upper, ext (g 0) s * ext (g 1) s *
          shearSq (baseGraph g h C) s / s.2^2)) := by
    refine (eventually_all_finset Cs).2 fun C hC => ?_
    filter_upwards [cut C hC, generator_limit hg C] with h hc hl
    simpa only [sub_add_cancel,zero_add] using hc.add hl
  obtain ⟨b,hb,hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp small
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro h hh C hC S hS
  have h0 := hh.1
  have h1 : h ∈ Ioo 0 a := ⟨h0,hh.2.trans_le (min_le_left _ _)⟩
  have h2 : h ∈ Ioo 0 b := ⟨h0,hh.2.trans_le (min_le_right _ _)⟩
  have m : insert 0 C ∈ regions ∧ insert 1 C ∈ regions ∧ C ∈ regions := by
    simp at hC
    rcases hC with rfl | rfl | rfl <;> simp [regions]
  have hc := (Metric.tendsto_nhds.mp (hB h2 C hC)) (η/4*h^4) (by positivity)
  filter_upwards [hc,hA h h1 _ m.1 _ (hS _ m.1),hA h h1 _ m.2.1 _ (hS _ m.2.1),
    hA h h1 _ m.2.2 _ (hS _ m.2.2)] with ε e u v w
  rw [Real.dist_eq] at e
  unfold displacedArea at e
  rw [abs_le]
  constructor <;> linarith only [abs_lt.mp e,abs_le.mp u.2.2,abs_le.mp v.2.2,abs_le.mp w.2.2]

end CleanHRT
