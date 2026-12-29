import Round3.Main
import TwoTeeth.Targets

/-!
# T1: the violation for any admissible teeth with positive overlap integral

The base project proves this for the comb of `exists_good_teeth`. The proof uses nothing of the comb
except `0 < shearOverlap g`, so it is repeated here with `g` as a variable.
-/

open MeasureTheory Filter Topology Set
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- **T1.** For every choice of four admissible teeth with `0 < shearOverlap g`, the regions built
from those same teeth violate `Δ ≥ 0`. -/
theorem violates_of_overlap_pos : T1 := by
  intro g hg hpos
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
  refine ⟨h, hh, τ, hτ, slice h τ, slice_isBoundarySlice hh hτ, isPartition hg hh hτ,
    fun I hI => ?_, m, m0, fun S hS => K1 τ ⟨t0, tl.1.1⟩ S fun I hI => (E I _).1 (hS I hI)⟩
  obtain ⟨f, -, hf⟩ := K2 τ ⟨t0.le, tl.1.2.le⟩ I hI
  exact ⟨_, (E I _).2 hf⟩

end CleanHRT.TwoTeeth
