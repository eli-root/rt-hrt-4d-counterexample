import CleanHRT.Statement
import CleanExist.Main
import Round3.CommonSlice
import Round3.Anchor

/-!
# The main theorem for regions of one boundary slice

As `joined`, but with one boundary slice `b` named once, and every HRT surface
taken in the prescription for the region itself: homologous to that set of points of `b`, inside a
bulk slice that meets the boundary in the whole of `b`.
-/

open Filter Topology Set
namespace CleanHRT

/-- **Main theorem.** There are a spacelike boundary slice `b` of empty AdS4 and a division of it
into `H`, four teeth and `O`, such that the ten regions `H ∪ I` have HRT surfaces, and the HRT
entropies violate `Δ ≥ 0` by a fixed amount at every small enough common cutoff. -/
theorem hrt_violation_on_slice :
    ∃ g : Fin 4 → ℝ → ℝ, Teeth g ∧ ∃ h > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ b : ℝ → ℝ → ℝ,
      IsBoundarySlice b ∧ IsPartition g h τ ∧
      (∀ I ∈ regions, ∃ S, IsHRTFor b (region g h τ I) S) ∧
      ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
        (∀ I ∈ regions, IsHRTFor b (region g h τ I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m := by
  obtain ⟨g, hg, hpos⟩ := exists_good_teeth
  have H := hrtGraphsExist hg
  obtain ⟨h₁, h1, H1⟩ := violation_tilted g hg hpos H
  obtain ⟨h₂, h2, H2⟩ := H.exists_hrt hg
  obtain ⟨h₃, h3, H3⟩ := isHRTFor_iff hg
  obtain ⟨h, hh, hl⟩ := exists_between (lt_min (lt_min h1 h2) h3)
  simp only [lt_min_iff] at hl
  obtain ⟨m, m0, τ₁, t1, K1⟩ := H1 h ⟨hh, hl.1.1⟩
  obtain ⟨τ₂, t2, K2⟩ := H2 h ⟨hh, hl.1.2⟩
  obtain ⟨τ, t0, tl⟩ := exists_between (lt_min (lt_min t1 t2) one_pos)
  simp only [lt_min_iff] at tl
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨t0, tl.2⟩
  have E := H3 h ⟨hh, hl.2⟩ τ hτ
  refine ⟨g, hg, h, hh, τ, hτ, slice h τ, slice_isBoundarySlice hh hτ, isPartition hg hh hτ,
    fun I hI => ?_, m, m0, fun S hS => K1 τ ⟨t0, tl.1.1⟩ S fun I hI => (E I _).1 (hS I hI)⟩
  obtain ⟨f, -, hf⟩ := K2 τ ⟨t0.le, tl.1.2.le⟩ I hI
  exact ⟨_, (E I _).2 hf⟩

end CleanHRT

#print axioms CleanHRT.hrt_violation_on_slice
#print axioms CleanHRT.isHRTFor_iff
#print axioms CleanHRT.nullDeform_anchor
