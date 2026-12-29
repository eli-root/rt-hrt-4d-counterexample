import CleanExist.Interface

/-! # Interface, part 2: rival surfaces and the quantitative end bounds -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Flat Gram entry of a patch. -/
def fgram (φ : Plane → Bulk) (s : Plane) (i j : Fin 2) : ℝ :=
  mink (fderiv ℝ φ s (pbasis i)) (fderiv ℝ φ s (pbasis j))

/-- Its determinant. -/
def fdet (φ : Plane → Bulk) (s : Plane) : ℝ := fgram φ s 0 0 * fgram φ s 1 1 - fgram φ s 0 1 ^ 2

/-- Second derivative of a component of a patch. -/
def ddc (φ : Plane → Bulk) (μ : Fin 4) (i j : Fin 2) (s : Plane) : ℝ :=
  pd i (pd j (fun s' => φ s' μ)) s

/-- Pointwise extremal equation on the patches of an extremal surface. -/
def PatchEq : Prop := ∀ S, IsSpacelikeSurface S → IsExtremal S → ∀ n, ∀ s ∈ S.D n,
  ∃ b : Fin 2 → ℝ, ∀ μ : Fin 4,
    fgram (S.φ n) s 1 1 * ddc (S.φ n) μ 0 0 s - 2 * fgram (S.φ n) s 0 1 * ddc (S.φ n) μ 0 1 s
      + fgram (S.φ n) s 0 0 * ddc (S.φ n) μ 1 1 s
      + (b 0 * pd 0 (fun s' => S.φ n s' μ) s + b 1 * pd 1 (fun s' => S.φ n s' μ) s)
      = if μ = 3 then -2 * fdet (S.φ n) s / S.φ n s 3 else 0

/-- Quantitative form of piece B: the constant at the ends is linear in the size of the data. -/
def PieceBStrong : Prop := ∃ K₀ > 0, ∀ R : ℝ, ∃ C : ℝ, ∀ K ∈ Ioc 0 K₀, ∀ e f, EdgeOK K e →
  (∀ y, ‖deriv e y‖ ≤ K) → (∀ y, ‖deriv (deriv e) y‖ ≤ K) → (∀ y, R < |y| → e y = 0) →
  SmallSol K e f → ∀ s ∈ upper, ‖f s - extRef e s‖ ≤ C * K * endWeight s ∧
    ‖fderiv ℝ (fun s' => f s' - extRef e s') s‖ ≤ C * K * endWeight s / s.2

end CleanHRT
