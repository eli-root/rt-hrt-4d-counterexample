import CleanSecond.GraphData
import CleanSecond.GraphDataSmall

/-! `graphData`, from `smallGraphs` and the bounds for the linear solution. -/
open Set
namespace CleanHRT

/-- **Piece F1.** -/
theorem graphData {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {δ C : ℝ} (L : LinPack g δ C) : GraphData g :=
  graphData_of (smallGraphs_holds hg) L

end CleanHRT

#print axioms CleanHRT.graphData
