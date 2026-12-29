import CleanHRT.Defs

/-!
# HRT surfaces for a region of one fixed boundary slice

`CleanHRT.Defs` tests homology against the edge of a region. Here the test is against the region
itself: a set `A` of points `(x, y)` on a given boundary slice `t = b (x, y)`. The bulk slice that
carries the homology must meet the boundary in the whole of that slice.
-/

open MeasureTheory Filter Topology Set

noncomputable section
namespace CleanHRT

/-- A spacelike slice `t = b(x, y)` of the boundary `z = 0`: any two of its points are spacelike
separated, and it closes at spatial infinity. -/
structure IsBoundarySlice (b : ℝ → ℝ → ℝ) : Prop where
  acausal : ∀ x y x' y', (x, y) ≠ (x', y') → (b x y - b x' y') ^ 2 < (x - x') ^ 2 + (y - y') ^ 2
  closes : Tendsto (fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2) - |b q.1 q.2|) (cocompact (ℝ × ℝ)) atTop

/-- `S` is spacelike homologous to the region `A` of the boundary slice `b`. There is an acausal
bulk slice that meets the boundary exactly in the slice `b`, and a relatively open part `R` of it
whose trace at `z = 0` is the interior of `A`, whose closure has trace the closure of `A`, and whose
relative boundary in the bulk is `S`. -/
def IsHomologousTo (b : ℝ → ℝ → ℝ) (A : Set (ℝ × ℝ)) (S : Surface) : Prop :=
  ∃ σ : Space → ℝ, IsAcausalSlice σ ∧ (∀ x y, σ (pt x y 0) = b x y) ∧
    ∃ R : Set Space, (∃ O : Set Space, IsOpen O ∧ R = O ∩ {p | 0 ≤ p 2}) ∧
      (∀ x y, pt x y 0 ∈ R ↔ (x, y) ∈ interior A) ∧
      (∀ x y, pt x y 0 ∈ closure R ↔ (x, y) ∈ closure A) ∧
      S.carrier = {p : Bulk | 0 < p 3 ∧ pt (p 1) (p 2) (p 3) ∈ closure R \ R ∧
        p 0 = σ (pt (p 1) (p 2) (p 3))}

/-- The surfaces that compete in the HRT prescription for the region `A` of the slice `b`. -/
structure IsCandidateFor (b : ℝ → ℝ → ℝ) (A : Set (ℝ × ℝ)) (S : Surface) : Prop where
  surface : IsSpacelikeSurface S
  extremal : IsExtremal S
  homologous : IsHomologousTo b A S

/-- An HRT surface of the region `A` of the boundary slice `b`: a competing surface whose area at
the common cutoff is, up to an error that vanishes as the cutoff is removed, at most that of every
competing surface. -/
def IsHRTFor (b : ℝ → ℝ → ℝ) (A : Set (ℝ × ℝ)) (S : Surface) : Prop :=
  IsCandidateFor b A S ∧ ∀ S', IsCandidateFor b A S' →
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.area ε ≤ S'.area ε + ENNReal.ofReal η

/-- The region `H ∪ I` as a set of points `(x, y)` of the slice. -/
def region (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) : Set (ℝ × ℝ) :=
  regionH g h τ ∪ ⋃ i ∈ I, toothRegion g h τ i

/-- `H`, the four teeth and `O` are pairwise disjoint and cover the slice. -/
def IsPartition (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) : Prop :=
  (regionH g h τ ∪ (⋃ i, toothRegion g h τ i) ∪ regionO g h τ = univ) ∧
  (Pairwise fun i j => Disjoint (toothRegion g h τ i) (toothRegion g h τ j)) ∧
  (∀ i, Disjoint (regionH g h τ) (toothRegion g h τ i) ∧
    Disjoint (regionO g h τ) (toothRegion g h τ i)) ∧
  Disjoint (regionH g h τ) (regionO g h τ)

end CleanHRT
