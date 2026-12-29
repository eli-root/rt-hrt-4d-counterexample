import CleanHRT.Defs
import Round3.Defs

/-!
# Targets: teeth 3 and 4 as two single neighbouring teeth

Lean index 0, 1, 2, 3 is tooth 1, 2, 3, 4. Everything here is a definition. The statements T1 to T4
are proved in `Plumbing.lean`, `Overlap.lean` and `Main.lean`; they are not Theorems 1 and 2 of the
notes. `Teeth`, `shearOverlap`, `regions`, `DeltaAt`, ... are those of the base project, unchanged.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- One tooth: the profile is positive exactly on one open interval. -/
def IsSingleTooth (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, a < b ∧ ∀ y, 0 < f y ↔ y ∈ Ioo a b

/-- The conclusion of `hrt_violation_on_slice`, for the given teeth `g`. (`area` sums are written
out so that this file needs only the two definition files.) -/
def Violates (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ h > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ b : ℝ → ℝ → ℝ,
    IsBoundarySlice b ∧ IsPartition g h τ ∧
    (∀ I ∈ regions, ∃ S, IsHRTFor b (region g h τ I) S) ∧
    ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRTFor b (region g h τ I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
        Delta (fun I => ((S I).area ε).toReal) ≤ -m

/-- **T1.** Any admissible teeth with positive overlap integral give the violation. -/
def T1 : Prop := ∀ g : Fin 4 → ℝ → ℝ, Teeth g → 0 < shearOverlap g → Violates g

/-- Order along the edge 2, 1, 3, 4, and a bound `X ≤ c` on the cross-ratio
`X = (t - a)(s - b) / ((t - b)(s - a))` for all points `b, a, s, t` of the teeth 2, 1, 3, 4. -/
def Close (c : ℝ) (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
    b < a ∧ a < s ∧ s < t ∧ (t - a) * (s - b) ≤ c * ((t - b) * (s - a))

/-- **T2.** Closeness with the constant `c > 1` makes the integral in (12) positive. -/
def T2 (c : ℝ) : Prop := 1 < c ∧
  ∀ g : Fin 4 → ℝ → ℝ, Teeth g → (∀ i, g i ≠ 0) → Close c g → 0 < shearOverlap g

/-- Teeth 1, 2 fixed; teeth 3, 4 are the same shape `φ`, scaled by `δ` and placed side by side at
`s₀`, with centres `κ δ` apart. -/
def narrowPair (g₁ g₂ φ : ℝ → ℝ) (s₀ κ δ : ℝ) : Fin 4 → ℝ → ℝ :=
  ![g₁, g₂, fun y => φ ((y - s₀) / δ), fun y => φ ((y - s₀) / δ - κ)]

/-- **T3**, the choice of shapes in the notes: narrow, equal, close together, away from 1 and 2. -/
def T3 : Prop := ∀ (g₁ g₂ φ : ℝ → ℝ) (s₀ κ : ℝ),
  (∀ f ∈ ({g₁, g₂, φ} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ IsSingleTooth f) →
  tsupport φ ⊆ Icc (-1) 1 → 2 < κ →
  (∀ b ∈ tsupport g₂, ∀ a ∈ tsupport g₁, b < a ∧ a < s₀) →
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), Teeth (narrowPair g₁ g₂ φ s₀ κ δ) ∧
    0 < shearOverlap (narrowPair g₁ g₂ φ s₀ κ δ) ∧ Violates (narrowPair g₁ g₂ φ s₀ κ δ)

/-- A smooth bump: 1 for `|y - c| ≤ r / 2`, 0 for `|y - c| ≥ r`, and Mathlib's
`ContDiffBump` in between (not an explicit formula; only the support is used). -/
def bumpAt (c r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  (⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump c)

/-- Four single teeth with numbers: centres -1, -2, 1, 5/4; radii 1/4, 1/4, 1/10, 1/10. -/
def fourTeeth : Fin 4 → ℝ → ℝ :=
  ![bumpAt (-1) (1 / 4) (by norm_num), bumpAt (-2) (1 / 4) (by norm_num),
    bumpAt 1 (1 / 10) (by norm_num), bumpAt (5 / 4) (1 / 10) (by norm_num)]

/-- **T4.** The violation for that one set of teeth. -/
def T4 : Prop := Teeth fourTeeth ∧ (∀ i, IsSingleTooth (fourTeeth i)) ∧ Violates fourTeeth

end CleanHRT.TwoTeeth
