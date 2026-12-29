import CleanExist.Areas

/-! # Least area from uniqueness of the points

If every candidate for an edge has the same points as the graph, the graph has least area. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- If every candidate has the points of a differentiable graph, that graph has least area. -/
theorem isLeast_of_carrier {E : Edge} {f : Plane → ℝ × ℝ} (hf : DifferentiableOn ℝ f upper)
    (H : ∀ S, IsCandidate E S → S.carrier = (graphSurface f).carrier) :
    IsLeast E (graphSurface f) := fun S hS _ _ => Eventually.of_forall fun ε => by
  rw [area_eq_of_carrier hf hS.surface (H S hS) ε]
  exact le_self_add

/-- Piece D gives the least-area property of every small solution. -/
theorem isLeast_of_pieceD (hD : PieceD) : ∃ K₀ > 0, ∀ K ≤ K₀, ∀ e f, EdgeOK K e → SmallSol K e f →
    IsLeast (edgeOf e) (graphSurface f) := by
  obtain ⟨K₀, h0, H⟩ := hD
  exact ⟨K₀, h0, fun K hK e f he hf =>
    isLeast_of_carrier (hf.smooth.differentiableOn (by norm_num)) (H K hK e f he hf)⟩

end CleanHRT
