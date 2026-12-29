import CleanHRT.TiltLimit
import CleanHRT.Transfer
import CleanHRT.Positive
import CleanHRT.Comparison
import CleanHRT.Overlap
import CleanHRT.Euler
import CleanHRT.Assembly
import CleanHRT.Candidate
import CleanSecond.All

/-!
# The target theorems

Every target is proved. The only hypothesis is `HRTGraphsExist g`, in two parts (`ExtremalGraphsExist g`
and `ExtremalGraphsLeast g`); `Join.lean` discharges it with `hrtGraphsExist`.
-/

open MeasureTheory Filter Topology Set

noncomputable section
namespace CleanHRT

/-- **Theorem 1 of the notes, eq. (7)**, for each of the regions at zero tilt: the null deformation
`N(λ)`, `λ = -h Φ_A`, of the exact surface has the area of the HRT surface up to `o(h⁴)`. -/
theorem theorem1 (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) (H : HRTGraphsExist g) : Theorem1 g := by
  obtain ⟨_, _, L⟩ := linBounds g hg
  exact theorem1_of hg boxFlux algK algT (graphData hg L) (rayGraph hg L)

/-- **Theorem 2 of the notes, eqs. (8) and (10)**: for `C = {2}, {3}, {2, 3}` (that is 3, 4, 34),
`I(1:2|HC) = S_H1C + S_H2C - S_HC - S_H12C = h² ∫ Φ₁ Φ₂ |σ_H12C|² dA₀ + o(h⁴)`. The last area is
that of the exact surface of eq. (3). -/
theorem theorem2 (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) (H : HRTGraphsExist g) : Theorem2 g := by
  obtain ⟨_, _, L⟩ := linBounds g hg
  exact mixed_transfer hg (theorem1 g hg H) (mixedCutoff hg L)

/-- The integrals converge at `z = 0` and far out. -/
theorem overlap_integrable (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) : OverlapIntegrable g := by
  exact overlap_proof hg

/-- Section 3 of the notes: some admissible teeth make the integral in (12) positive. -/
theorem exists_good_teeth : ∃ g, Teeth g ∧ 0 < shearOverlap g := by
  exact teeth_witness

/-- **Eq. (12)**: `Δ = -2 h² ∫ Φ₁ Φ₂ tr(σ_H123 σ_H124) dA₀ + o(h⁴)` on the null planes. -/
theorem eq12 (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) (H : HRTGraphsExist g) :
    ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
        |DeltaAt S ε + 2 * h ^ 4 * shearOverlap g| ≤ η * h ^ 4 :=
  eq12_of_theorems hg (theorem1 g hg H) (theorem2 g hg H) (overlap_integrable g hg)

/-- The violation on the two null planes. -/
theorem violation_null (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) (hpos : 0 < shearOverlap g)
    (H : HRTGraphsExist g) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m :=
  violation_null_of_eq12 g hpos (eq12 g hg H)

/-- The violation on the null planes survives at every small enough positive tilt, at fixed small
height, with a tilt that does not depend on the cutoff. (Continuity of each area at a fixed cutoff, as
the notes word it, is `area_continuous_in_tilt`.) -/
theorem violation_tilted (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) (hpos : 0 < shearOverlap g)
    (H : HRTGraphsExist g) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∃ m > 0, ∃ τ₁ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₁,
      ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h τ I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m := by
  obtain ⟨_, _, L⟩ := linBounds g hg
  exact tilted_of hg boxFlux (graphData hg L) (tiltCont hg) H (violation_null g hg hpos H)

/-- The violation on a nearby spacelike slice, for given teeth. -/
theorem violation_spacelike (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) (hpos : 0 < shearOverlap g)
    (H : HRTGraphsExist g) :
    ∃ h > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, OnCommonSlice g h τ ∧
      (∀ I ∈ regions, ∃ S, IsHRT (edge g h τ I) S) ∧
      ∃ m > 0, ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h τ I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m := by
  obtain ⟨h₁, h₁0, H1⟩ := violation_tilted g hg hpos H
  obtain ⟨h₂, h₂0, H2⟩ := H.exists_hrt hg
  have hmin : 0 < min h₁ h₂ := lt_min h₁0 h₂0
  have hl := min_le_left h₁ h₂
  have hr := min_le_right h₁ h₂
  obtain ⟨m, m0, τ₁, τ₁0, K1⟩ := H1 (min h₁ h₂ / 2) ⟨by linarith, by linarith⟩
  obtain ⟨τ₂, τ₂0, K2⟩ := H2 (min h₁ h₂ / 2) ⟨by linarith, by linarith⟩
  obtain ⟨τ, t0, t1, t2, t3⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < τ₁ ∧ τ ≤ τ₂ ∧ τ < 1 := by
    refine ⟨min (min τ₁ τ₂) 1 / 2, ?_, ?_, ?_, ?_⟩
    · have : 0 < min (min τ₁ τ₂) 1 := lt_min (lt_min τ₁0 τ₂0) one_pos
      linarith
    · have := (min_le_left (min τ₁ τ₂) 1).trans (min_le_left _ _); linarith
    · have := (min_le_left (min τ₁ τ₂) 1).trans (min_le_right _ _); linarith
    · have := min_le_right (min τ₁ τ₂) 1; linarith
  refine ⟨min h₁ h₂ / 2, by linarith, τ, ⟨t0, t3⟩, slice_ok g hg (by linarith) ⟨t0, t3⟩,
    fun I hI => ?_, m, m0, K1 τ ⟨t0, t1⟩⟩
  obtain ⟨f, -, hf⟩ := K2 τ ⟨t0.le, t2⟩ I hI
  exact ⟨_, hf⟩

/-- **Main theorem.** If, for every choice of teeth, the HRT surfaces at small height and tilt exist
and are small tame graphs (`HRTGraphsExist`, proved in `CleanExist/Main.lean`), then there are four teeth and a spacelike boundary
slice of empty AdS4 on which the HRT entropies violate `Δ ≥ 0` by a fixed amount at every small
enough common cutoff. -/
theorem hrt_violation (H : ∀ g, Teeth g → HRTGraphsExist g) :
    ∃ g : Fin 4 → ℝ → ℝ, Teeth g ∧ ∃ h > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, OnCommonSlice g h τ ∧
      (∀ I ∈ regions, ∃ S, IsHRT (edge g h τ I) S) ∧
      ∃ m > 0, ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h τ I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m := by
  obtain ⟨g, hg, hpos⟩ := exists_good_teeth
  exact ⟨g, hg, violation_spacelike g hg hpos (H g hg)⟩

/-- `i₈ = Δ - I(1:2) - I(3:4)`, so `i₈ ≤ Δ` once the two mutual informations of the strips are
nonnegative. That is ordinary subadditivity, a separate input for the strips 1, 2, 3, 4 that this
development does not define or prove. -/
theorem i8_le (Δ s1 s2 s12 s3 s4 s34 : ℝ) (h12 : s12 ≤ s1 + s2) (h34 : s34 ≤ s3 + s4) :
    Δ + s12 + s34 - s1 - s2 - s3 - s4 ≤ Δ := by linarith

end CleanHRT
