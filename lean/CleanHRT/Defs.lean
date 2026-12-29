import Mathlib

/-!
# Definitions: HRT surfaces in empty AdS4 and the four-tooth configuration

Equation numbers are those of an earlier draft of the paper ("the notes"); see `README.md`.
Metric `ds² = z⁻²(-dt² + dx² + dy² + dz²)`, `u = t - x`, `v = t + x`, units `4 G_N = 1`.
Teeth 1, 2, 3, 4 of the notes are the indices 0, 1, 2, 3 here.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Poincaré coordinates `(t, x, y, z)`; the bulk is `z > 0`. -/
abbrev Bulk := Fin 4 → ℝ
/-- Spatial coordinates `(x, y, z)`. -/
abbrev Space := Fin 3 → ℝ
/-- Parameter plane; for graphs the coordinates are `(y, z)`. -/
abbrev Plane := ℝ × ℝ

/-- Flat Minkowski form. -/
def mink (a b : Bulk) : ℝ := -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- The AdS4 metric at the point `p`. -/
def adsInner (p a b : Bulk) : ℝ := mink a b / (p 3) ^ 2

/-- Coordinate vectors of the parameter plane. -/
def pbasis : Fin 2 → Plane := ![(1, 0), (0, 1)]

/-- Induced metric of a parametrized surface. -/
def gram (φ : Plane → Bulk) (s : Plane) (i j : Fin 2) : ℝ :=
  adsInner (φ s) (fderiv ℝ φ s (pbasis i)) (fderiv ℝ φ s (pbasis j))

/-- Area element of a parametrized surface. -/
def areaDensity (φ : Plane → Bulk) (s : Plane) : ℝ :=
  √(gram φ s 0 0 * gram φ s 1 1 - gram φ s 0 1 ^ 2)

/-! ### Surfaces of any topology -/

/-- A two-surface given by countably many patches `φ n` on `D n`. The smaller sets `D' n` cut it
into disjoint pieces, so that its area can be written down. -/
structure Surface where
  φ : ℕ → Plane → Bulk
  D : ℕ → Set Plane
  D' : ℕ → Set Plane

/-- The points of the surface. -/
def Surface.carrier (S : Surface) : Set Bulk := ⋃ n, S.φ n '' S.D n

/-- An embedded `C²` spacelike surface in the bulk. -/
structure IsSpacelikeSurface (S : Surface) : Prop where
  isOpen_dom : ∀ n, IsOpen (S.D n)
  smooth : ∀ n, ContDiffOn ℝ 2 (S.φ n) (S.D n)
  bulk : ∀ n, ∀ s ∈ S.D n, 0 < S.φ n s 3
  spacelike : ∀ n, ∀ s ∈ S.D n,
    0 < gram (S.φ n) s 0 0 ∧ 0 < gram (S.φ n) s 0 0 * gram (S.φ n) s 1 1 - gram (S.φ n) s 0 1 ^ 2
  inj : ∀ n, InjOn (S.φ n) (S.D n)
  embedded : ∀ n, ∀ O ⊆ S.D n, IsOpen O → ∃ W : Set Bulk, IsOpen W ∧ S.φ n '' O = W ∩ S.carrier
  measurable_piece : ∀ n, MeasurableSet (S.D' n)
  piece_sub : ∀ n, S.D' n ⊆ S.D n
  piece_cover : (⋃ n, S.φ n '' S.D' n) = S.carrier
  piece_disjoint : Pairwise fun m n => Disjoint (S.φ m '' S.D' m) (S.φ n '' S.D' n)

/-- Extremal: the first variation of the area vanishes for every smooth deformation with compact
support inside a patch. -/
def IsExtremal (S : Surface) : Prop :=
  ∀ n, ∀ ψ : Plane → Bulk, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S.D n →
    HasDerivAt
      (fun a : ℝ => ∫ s, (areaDensity (fun s' => S.φ n s' + a • ψ s') s - areaDensity (S.φ n) s))
      0 0

/-! ### Anchoring and homology -/

/-- A boundary edge `y ↦ (t, x) = (T y, X y)` on `z = 0`. The region it bounds is on the side of
smaller `x`. -/
structure Edge where
  T : ℝ → ℝ
  X : ℝ → ℝ

/-- `(x, y, z)` as a point of space. -/
def pt (x y z : ℝ) : Space := ![x, y, z]

/-- A slice `t = σ(x, y, z)`, `z ≥ 0`, with any two of its points spacelike separated, that closes
at the point at spatial infinity of the conformal boundary. -/
structure IsAcausalSlice (σ : Space → ℝ) : Prop where
  acausal : ∀ p q : Space, 0 ≤ p 2 → 0 ≤ q 2 → p ≠ q →
    (σ p - σ q) ^ 2 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2
  closes : Tendsto (fun p : Space => √((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) - |σ p|)
    (cocompact Space ⊓ 𝓟 {p | 0 ≤ p 2}) atTop

/-- Spacelike homology. There is an acausal bulk slice through the edge and a relatively open part
`R` of it whose trace on `z = 0` is the side `x < X y` of the edge, and the surface is the
relative boundary of `R` in the bulk. This also anchors the surface at the edge. -/
def IsHomologous (E : Edge) (S : Surface) : Prop :=
  ∃ σ : Space → ℝ, IsAcausalSlice σ ∧ (∀ y, σ (pt (E.X y) y 0) = E.T y) ∧
    ∃ R : Set Space, (∃ O : Set Space, IsOpen O ∧ R = O ∩ {p | 0 ≤ p 2}) ∧
      (∀ x y, pt x y 0 ∈ R ↔ x < E.X y) ∧
      (∀ x y, pt x y 0 ∈ closure R ↔ x ≤ E.X y) ∧
      S.carrier = {p : Bulk | 0 < p 3 ∧ pt (p 1) (p 2) (p 3) ∈ closure R \ R ∧
        p 0 = σ (pt (p 1) (p 2) (p 3))}

/-! ### Area at the common cutoff, and HRT surfaces -/

/-- The common cutoff `ε ≤ z ≤ 1/ε`, `|y| ≤ 1/ε`. -/
def cutoffBox (ε : ℝ) : Set Bulk := {p | ε ≤ p 3 ∧ p 3 ≤ 1 / ε ∧ |p 2| ≤ 1 / ε}

/-- Area of the part of the surface inside the cutoff, possibly infinite. -/
def Surface.area (S : Surface) (ε : ℝ) : ENNReal :=
  ∑' n, ∫⁻ s in S.D' n ∩ S.φ n ⁻¹' cutoffBox ε, ENNReal.ofReal (areaDensity (S.φ n) s)

/-- The surfaces that compete in the HRT prescription for the edge `E`. -/
structure IsCandidate (E : Edge) (S : Surface) : Prop where
  surface : IsSpacelikeSurface S
  extremal : IsExtremal S
  homologous : IsHomologous E S

/-- At the common cutoff the area of `S` is, up to an error that vanishes as the cutoff is removed,
at most that of every candidate for the edge `E`. -/
def IsLeast (E : Edge) (S : Surface) : Prop :=
  ∀ S', IsCandidate E S' →
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.area ε ≤ S'.area ε + ENNReal.ofReal η

/-- An HRT surface: a candidate of least area. -/
def IsHRT (E : Edge) (S : Surface) : Prop := IsCandidate E S ∧ IsLeast E S

/-! ### The four teeth -/

/-- Admissible tooth profiles: smooth, compactly supported, with values in `[0, 1]` and separated
supports. -/
structure Teeth (g : Fin 4 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (g i)
  compact : ∀ i, HasCompactSupport (g i)
  nonneg : ∀ i y, 0 ≤ g i y
  le_one : ∀ i y, g i y ≤ 1
  separated : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))

/-- Sum of the profiles of teeth 1, 2 that are absent from the region `H ∪ I`. -/
def removed (g : Fin 4 → ℝ → ℝ) (I : Finset (Fin 4)) (y : ℝ) : ℝ :=
  ∑ i ∈ ({0, 1} : Finset (Fin 4)) \ I, g i y

/-- Sum of the profiles of teeth 3, 4 that are present in the region `H ∪ I`. -/
def added (g : Fin 4 → ℝ → ℝ) (I : Finset (Fin 4)) (y : ℝ) : ℝ :=
  ∑ i ∈ ({2, 3} : Finset (Fin 4)) ∩ I, g i y

/-- Edge value of `u`. At tilt `τ = 0` the edge lies on the two null planes `u = 0`, `v = 0`. -/
def uEdge (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (y : ℝ) : ℝ :=
  h * (τ * removed g I y - added g I y)

/-- Edge value of `v`. -/
def vEdge (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (y : ℝ) : ℝ :=
  h * (τ * added g I y - removed g I y)

/-- The edge of the region `H ∪ I`, at height `h` and tilt `τ`. -/
def edge (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) : Edge where
  T y := (uEdge g h τ I y + vEdge g h τ I y) / 2
  X y := (vEdge g h τ I y - uEdge g h τ I y) / 2

/-- The ten regions `H ∪ I` in `Δ`. -/
def regions : Finset (Finset (Fin 4)) :=
  {{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {2}, {3}, {0, 1}, {0, 2, 3}, {1, 2, 3}}

/-- `Δ = i₈ + I(1:2) + I(3:4)`; `S I` is the entropy of `H ∪ I`. -/
def Delta (S : Finset (Fin 4) → ℝ) : ℝ :=
  S {0, 2} + S {0, 3} + S {1, 2} + S {1, 3} + S {2, 3}
    - S {2} - S {3} - S {0, 1} - S {0, 2, 3} - S {1, 2, 3}

/-- The strip of tooth `i` on the boundary, in the coordinates `(x, y)`. -/
def toothRegion (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (i : Fin 4) : Set (ℝ × ℝ) :=
  if i ∈ ({0, 1} : Finset (Fin 4)) then
    {q | -((1 + τ) * h / 2 * g i q.2) < q.1 ∧ q.1 ≤ 0}
  else {q | 0 < q.1 ∧ q.1 ≤ (1 + τ) * h / 2 * g i q.2}

/-- The region `H`. -/
def regionH (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ -((1 + τ) * h / 2 * (g 0 q.2 + g 1 q.2))}

/-- The region `O`. -/
def regionO (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) : Set (ℝ × ℝ) :=
  {q | (1 + τ) * h / 2 * (g 2 q.2 + g 3 q.2) < q.1}

/-- All six regions lie on one spacelike slice `t = b(x, y)` of the boundary, are disjoint and
cover it, and the edge of every `H ∪ I` is the one named `edge g h τ I`. -/
def OnCommonSlice (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) : Prop :=
  ∃ b : ℝ → ℝ → ℝ,
    (∀ x y x' y', (x, y) ≠ (x', y') → (b x y - b x' y') ^ 2 < (x - x') ^ 2 + (y - y') ^ 2) ∧
    Tendsto (fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2) - |b q.1 q.2|) (cocompact (ℝ × ℝ)) atTop ∧
    (∀ I y, b ((edge g h τ I).X y) y = (edge g h τ I).T y) ∧
    (∀ I, regionH g h τ ∪ ⋃ i ∈ I, toothRegion g h τ i = {q | q.1 ≤ (edge g h τ I).X q.2}) ∧
    (regionH g h τ ∪ (⋃ i, toothRegion g h τ i) ∪ regionO g h τ = univ) ∧
    (Pairwise fun i j => Disjoint (toothRegion g h τ i) (toothRegion g h τ j)) ∧
    (∀ i, Disjoint (regionH g h τ) (toothRegion g h τ i) ∧
      Disjoint (regionO g h τ) (toothRegion g h τ i)) ∧
    Disjoint (regionH g h τ) (regionO g h τ)

/-! ### Graphs and the existence statement -/

/-- The open half-plane `z > 0`. -/
def upper : Set Plane := {s | 0 < s.2}

/-- The point `(u, v, y, z)` written in the coordinates `(t, x, y, z)`. -/
def ofUV (u v y z : ℝ) : Bulk := ![(u + v) / 2, (v - u) / 2, y, z]

/-- The graph `(u, v) = f (y, z)` as a surface with one patch. -/
def graphSurface (f : Plane → ℝ × ℝ) : Surface where
  φ _ s := ofUV (f s).1 (f s).2 s.1 s.2
  D n := if n = 0 then upper else ∅
  D' n := if n = 0 then upper else ∅

/-- An explicit extension of the edge data into the bulk, used only to say what "close to the edge
data" means. It equals the edge data up to `O(z²)`. -/
def edgeExt (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ × ℝ :=
  (uEdge g h τ I s.1 / (1 + s.2 ^ 2) ^ 2, vEdge g h τ I s.1 / (1 + s.2 ^ 2) ^ 2)

/-- The weight `z² (1 + y² + z²)^(-5/4)`: it vanishes like `z²` at the edge, and at infinity. -/
def endWeight (s : Plane) : ℝ := s.2 ^ 2 * (1 + s.1 ^ 2 + s.2 ^ 2) ^ (-(5 / 4) : ℝ)

/-- Control at the ends: `f` agrees with the edge data to order `z²` and decays far out, with one
derivative. The constant `M` is not required to be uniform in anything. -/
def TameEnds (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (f : Plane → ℝ × ℝ) : Prop :=
  ∃ M : ℝ, ∀ s ∈ upper,
    ‖f s - edgeExt g h τ I s‖ ≤ M * endWeight s ∧
    ‖fderiv ℝ (fun s' => f s' - edgeExt g h τ I s') s‖ ≤ M * endWeight s / s.2

/-- A small tame extremal graph for the region `H ∪ I`: the graph `(u, v) = f (y, z)` is `C²`,
extremal, of slope at most `1/10`, and tame at the ends. -/
structure GoodGraph (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (f : Plane → ℝ × ℝ) :
    Prop where
  smooth : ContDiffOn ℝ 2 f upper
  extremal : IsExtremal (graphSurface f)
  slope : ∀ s ∈ upper, ‖fderiv ℝ f s‖ ≤ 1 / 10
  tame : TameEnds g h τ I f

/-- **Part 1: existence.** At every small height `h` and every small enough tilt `τ`,
zero included, each of the ten edges bounds a small tame extremal graph. -/
def ExtremalGraphsExist (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ τ₁ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₁, ∀ I ∈ regions,
    ∃ f : Plane → ℝ × ℝ, GoodGraph g h τ I f

/-- **Part 2: least area.** For the same small `h` and `τ`, such a graph has least area
among all spacelike extremal surfaces with the same edge that are homologous to the region, of any
topology. This is the global half of the HRT prescription. -/
def ExtremalGraphsLeast (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ τ₁ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₁, ∀ I ∈ regions,
    ∀ f : Plane → ℝ × ℝ, GoodGraph g h τ I f → IsLeast (edge g h τ I) (graphSurface f)

/-- **The existence statement** (proved for all teeth in `CleanExist/Main.lean`), in two parts: for the teeth `g`, at small height and small tilt the HRT
surfaces of the ten regions exist and are small tame graphs. Nothing in it mentions `Δ`, the linear
solution, or the size of any area. -/
def HRTGraphsExist (g : Fin 4 → ℝ → ℝ) : Prop := ExtremalGraphsExist g ∧ ExtremalGraphsLeast g

/-! ### The linear solution, the null deformation and the shear of the notes -/

/-- The bulk extension `Φ` of a profile, eq. (4): the Poisson-type integral
`Φ(y, z) = ∫ (2/π) (1 + r²)⁻² g(y - z r) dr`. -/
def ext (g : ℝ → ℝ) (s : Plane) : ℝ := ∫ r : ℝ, 2 / (Real.pi * (1 + r ^ 2) ^ 2) * g (s.1 - s.2 * r)

/-- Partial derivatives in `(y, z)`: index 0 is `y`, index 1 is `z`. -/
def pd (i : Fin 2) (f : Plane → ℝ) (s : Plane) : ℝ := fderiv ℝ f s (pbasis i)

/-- The shear of the graph `u = f, v = 0` along `k` with `k^v = 1`, eq. (5) with `f = -hΦ`:
`σᵃ_b = ½ (∂_a ∂_b f - δ_ab z⁻¹ ∂_z f)`. -/
def shear (f : Plane → ℝ) (s : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => (pd a (pd b f) s - (if a = b then pd 1 f s / s.2 else 0)) / 2

/-- `|σ|² = σ_ab σ^ab = tr σ²`. -/
def shearSq (f : Plane → ℝ) (s : Plane) : ℝ := (shear f s * shear f s).trace

/-- The point at affine parameter `lam` on the null geodesic that leaves the graph `u = f, v = 0`
at `s` with tangent `k`, `k^v = 1`. In these coordinates it is a straight line, and the affine
parameter of AdS gives the coordinate displacement `lam / (1 - b lam)`, `b = k^z / z`. (Not derived
in Lean; the theorems use only the formula.) -/
def nullPoint (f : Plane → ℝ) (lam : ℝ) (s : Plane) : Bulk :=
  let c := lam / (1 - pd 1 f s / (2 * s.2) * lam)
  ofUV (f s + c * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)) c
    (s.1 + c * (pd 0 f s / 2)) (s.2 + c * (pd 1 f s / 2))

/-- The deformed surface `N(lam)` of the notes, with `lam` varying from point to point. -/
def nullDeform (f lam : Plane → ℝ) : Surface where
  φ _ s := nullPoint f (lam s) s
  D n := if n = 0 then upper else ∅
  D' n := if n = 0 then upper else ∅

/-- `-h Φ_C`: by eq. (3) the exact surface with teeth 3, 4 of `I` added and none of 1, 2 removed
(proved as `exact_null_graph`). -/
def baseGraph (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ :=
  -h * ext (added g I) s

/-- `λ = -h Φ_A`, the affine distance that removes the teeth 1, 2 absent from `I`. -/
def affineShift (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ :=
  -h * ext (removed g I) s

/-- The integral in (12) at `h = 1`: `∫ Φ₁ Φ₂ tr(σ₃ σ₄) z⁻² dy dz`. -/
def shearOverlap (g : Fin 4 → ℝ → ℝ) : ℝ :=
  ∫ s in upper, ext (g 0) s * ext (g 1) s *
    (shear (ext (g 2)) s * shear (ext (g 3)) s).trace / s.2 ^ 2

end CleanHRT
