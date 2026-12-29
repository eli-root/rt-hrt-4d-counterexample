import CleanExist.Main
open CleanHRT
example : ∀ g : Fin 4 → ℝ → ℝ, Teeth g → HRTGraphsExist g := fun _ hg => hrtGraphsExist hg
#print axioms CleanHRT.hrtGraphsExist
#print axioms CleanHRT.smallGraphs
#print axioms CleanHRT.linSolver_holds
#print axioms CleanHRT.pieceA
#print axioms CleanHRT.pieceD_holds
