import CleanExist.Interface

/-! What `graphData` uses of `smallGraphs`, as a statement about `g`. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def SmallGraphs (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, C * h ≤ 1 / 100 ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
    ∀ I : Finset (Fin 4), ∃ f : Plane → ℝ × ℝ, ContDiffOn ℝ 2 f upper ∧
      IsExtremal (graphSurface f) ∧ (∀ s ∈ upper, ‖fderiv ℝ f s‖ ≤ 1 / 10) ∧
      (∀ s ∈ upper, ‖f s - edgeExt g h τ I s‖ ≤ C * h * endWeight s ∧
        ‖fderiv ℝ (fun s' => f s' - edgeExt g h τ I s') s‖ ≤ C * h * endWeight s / s.2) ∧
      ∀ S, IsCandidate (edge g h τ I) S → S.carrier = (graphSurface f).carrier

end CleanHRT
