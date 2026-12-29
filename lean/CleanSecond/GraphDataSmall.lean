import CleanSecond.GraphDataDef
import CleanExist.Main

open Set
namespace CleanHRT

theorem smallGraphs_holds {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) : SmallGraphs g := by
  obtain ⟨C, C0, h₀, h0, H⟩ := smallGraphs hg
  refine ⟨C, C0, h₀, h0, fun h hh => ⟨(H h hh).1, fun τ ht I => ?_⟩⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := (H h hh).2 τ ht I
  exact ⟨f, f1.smooth, f2, f1.slope (H h hh).1, f3, f4⟩

end CleanHRT

#print axioms CleanHRT.smallGraphs_holds
