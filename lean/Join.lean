import CleanExist.Main
import CleanHRT.Statement
open CleanHRT Filter Topology Set
/-- The main theorem with the existence hypothesis discharged. -/
theorem joined : ∃ g : Fin 4 → ℝ → ℝ, Teeth g ∧ ∃ h > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, OnCommonSlice g h τ ∧
      (∀ I ∈ regions, ∃ S, IsHRT (edge g h τ I) S) ∧
      ∃ m > 0, ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h τ I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m :=
  hrt_violation fun _ hg => hrtGraphsExist hg
#print axioms joined
#print axioms CleanHRT.exists_good_teeth
#print axioms CleanHRT.overlap_integrable
#print axioms CleanHRT.hrtGraphsExist
#print axioms CleanHRT.Tilt.linear_tilt
#print axioms CleanHRT.theorem1
#print axioms CleanHRT.mixedCutoff
#print axioms CleanHRT.theorem2
#print axioms CleanHRT.eq12
#print axioms CleanHRT.violation_null
#print axioms CleanHRT.violation_tilted
#print axioms CleanHRT.hrt_violation
