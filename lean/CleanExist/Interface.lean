import CleanHRT.Defs

/-!
# Interface between the pieces of the existence project

The graph equation, cleared of roots and denominators, and the bounds that pass from the
existence part to the other parts. Index 0 is `y`, index 1 is `z`; `f = (u, v)`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Second component helpers. -/
def fu (f : Plane → ℝ × ℝ) : Plane → ℝ := fun s => (f s).1
def fv (f : Plane → ℝ × ℝ) : Plane → ℝ := fun s => (f s).2

/-- `q_ab = X_a X_b - T_a T_b = -(u_a v_b + v_a u_b)/2`, so that the flat induced metric is `1 + q`. -/
def qq (f : Plane → ℝ × ℝ) (a b : Fin 2) (s : Plane) : ℝ :=
  -(pd a (fu f) s * pd b (fv f) s + pd a (fv f) s * pd b (fu f) s) / 2

/-- `adj(1+q)^{ab} w_ab - (2/z) det(1+q) w_z`. -/
def graphOp (f : Plane → ℝ × ℝ) (w : Plane → ℝ) (s : Plane) : ℝ :=
  (1 + qq f 1 1 s) * pd 0 (pd 0 w) s - 2 * qq f 0 1 s * pd 0 (pd 1 w) s
    + (1 + qq f 0 0 s) * pd 1 (pd 1 w) s
    - 2 * ((1 + qq f 0 0 s) * (1 + qq f 1 1 s) - qq f 0 1 s ^ 2) * (pd 1 w s / s.2)

/-- The graph equation. -/
def GraphEq (f : Plane → ℝ × ℝ) : Prop :=
  ∀ s ∈ upper, graphOp f (fu f) s = 0 ∧ graphOp f (fv f) s = 0

/-- Admissible edge data of size `K`: `y ↦ (u, v)`. -/
structure EdgeOK (K : ℝ) (e : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ e
  compact : HasCompactSupport e
  small : ∀ y, ‖e y‖ ≤ K

/-- The edge with null coordinates `e`. -/
def edgeOf (e : ℝ → ℝ × ℝ) : Edge where
  T y := ((e y).1 + (e y).2) / 2
  X y := ((e y).2 - (e y).1) / 2

/-- A solution of the graph equation with edge data `e` and all bounds of size `K`. -/
structure SmallSol (K : ℝ) (e : ℝ → ℝ × ℝ) (f : Plane → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f upper
  eq : GraphEq f
  d1 : ∀ s ∈ upper, ∀ a, |pd a (fu f) s| ≤ K ∧ |pd a (fv f) s| ≤ K
  dz : ∀ s ∈ upper, |pd 1 (fu f) s| ≤ K * (s.2 / (1 + s.2)) ∧ |pd 1 (fv f) s| ≤ K * (s.2 / (1 + s.2))
  d2 : ∀ s ∈ upper, ∀ a b, |pd a (pd b (fu f)) s| ≤ K / (1 + s.2) ∧
    |pd a (pd b (fv f)) s| ≤ K / (1 + s.2)
  trace : ∀ s ∈ upper, ‖f s - e s.1‖ ≤ K * s.2

/-- The reference extension of edge data `e`; for `edge g h τ I` it is `edgeExt g h τ I`. -/
def extRef (e : ℝ → ℝ × ℝ) (s : Plane) : ℝ × ℝ :=
  ((e s.1).1 / (1 + s.2 ^ 2) ^ 2, (e s.1).2 / (1 + s.2 ^ 2) ^ 2)

/-- Null edge data of the region `H ∪ I`. -/
def edgeData (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (y : ℝ) : ℝ × ℝ :=
  (uEdge g h τ I y, vEdge g h τ I y)

theorem edgeOf_edgeData (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) :
    edgeOf (edgeData g h τ I) = edge g h τ I := rfl

theorem extRef_edgeData (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) :
    extRef (edgeData g h τ I) = edgeExt g h τ I := rfl

/-! ### The pieces (statements only; each is proved in its own file) -/

/-- Piece A: existence for small data. -/
def PieceA : Prop := ∀ g, Teeth g → ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ τ ∈ Icc (0 : ℝ) 1,
  ∀ I : Finset (Fin 4), ∃ f, SmallSol (C * h) (edgeData g h τ I) f

/-- Piece B0: maximum principle bound, no larger than the edge data. -/
def PieceBdd : Prop := ∃ K₀ > 0, ∀ K ≤ K₀, ∀ e f, EdgeOK K e → SmallSol K e f →
  ∀ s ∈ upper, ‖f s‖ ≤ K

/-- Piece B: decay at the ends. -/
def PieceB : Prop := ∃ K₀ > 0, ∀ K ≤ K₀, ∀ e f, EdgeOK K e → SmallSol K e f →
  ∃ M : ℝ, ∀ s ∈ upper, ‖f s - extRef e s‖ ≤ M * endWeight s ∧
    ‖fderiv ℝ (fun s' => f s' - extRef e s') s‖ ≤ M * endWeight s / s.2

/-- Piece C: the graph equation makes the graph extremal. -/
def PieceC : Prop := ∃ K₀ > 0, ∀ K ≤ K₀, ∀ e f, SmallSol K e f → IsExtremal (graphSurface f)

/-- Piece D: every candidate has the same points as the small graph. -/
def PieceD : Prop := ∃ K₀ > 0, ∀ K ≤ K₀, ∀ e f, EdgeOK K e → SmallSol K e f →
  ∀ S, IsCandidate (edgeOf e) S → S.carrier = (graphSurface f).carrier

/-- Piece E: a surface with the same points as a small graph has the same area. -/
def PieceE : Prop := ∃ K₀ > 0, ∀ K ≤ K₀, ∀ e f, SmallSol K e f → ∀ S, IsSpacelikeSurface S →
  S.carrier = (graphSurface f).carrier → ∀ ε > 0, S.area ε = (graphSurface f).area ε

end CleanHRT
