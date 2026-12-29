import Mathlib

/-!
# One frequency: `a'' - (2/z) a' - κ² a = F` on `z > 0`, `a(0) = 0`, `a` bounded

Explicit solution by the kernel built from `p = (1+κz)e^{-κz}` and `q = κz cosh κz - sinh κz`,
with bounds that do not depend on `κ > 0`.
-/

open MeasureTheory Filter Topology Set

noncomputable section
namespace CleanHRT.Ode

def pp (κ z : ℝ) : ℝ := (1 + κ * z) * Real.exp (-(κ * z))
def qq (κ z : ℝ) : ℝ := κ * z * Real.cosh (κ * z) - Real.sinh (κ * z)
def pp' (κ z : ℝ) : ℝ := -(κ ^ 2 * z * Real.exp (-(κ * z)))
def qq' (κ z : ℝ) : ℝ := κ ^ 2 * z * Real.sinh (κ * z)

/-- `∫₀ᶻ q F t⁻² dt`. -/
def I0 (κ : ℝ) (F : ℝ → ℂ) (z : ℝ) : ℂ := ∫ t in Ioc 0 z, ((qq κ t / t ^ 2 : ℝ) : ℂ) * F t
/-- `∫_z^∞ p F t⁻² dt`. -/
def I1 (κ : ℝ) (F : ℝ → ℂ) (z : ℝ) : ℂ := ∫ t in Ioi z, ((pp κ t / t ^ 2 : ℝ) : ℂ) * F t

/-- The solution. -/
def sol (κ : ℝ) (F : ℝ → ℂ) (z : ℝ) : ℂ :=
  -((pp κ z : ℂ) * I0 κ F z + (qq κ z : ℂ) * I1 κ F z) / (κ : ℂ) ^ 3
/-- Its derivative. -/
def dsol (κ : ℝ) (F : ℝ → ℂ) (z : ℝ) : ℂ :=
  -((pp' κ z : ℂ) * I0 κ F z + (qq' κ z : ℂ) * I1 κ F z) / (κ : ℂ) ^ 3
/-- Its second derivative. -/
def ddsol (κ : ℝ) (F : ℝ → ℂ) (z : ℝ) : ℂ :=
  F z + (κ : ℂ) ^ 2 * sol κ F z + 2 / (z : ℂ) * dsol κ F z

/-- The derivatives are what they should be. -/
def Deriv : Prop := ∀ κ > 0, ∀ F : ℝ → ℂ, ∀ B, ContinuousOn F (Ioi 0) →
  (∀ t > 0, ‖F t‖ ≤ B / (1 + t)) → ∀ z > 0,
    HasDerivAt (sol κ F) (dsol κ F z) z ∧ HasDerivAt (dsol κ F) (ddsol κ F z) z

/-- The uniform bounds. -/
def Bounds : Prop := ∃ C : ℝ, 0 < C ∧ ∀ κ > 0, ∀ F : ℝ → ℂ, ∀ B, ContinuousOn F (Ioi 0) →
  (∀ t > 0, ‖F t‖ ≤ B / (1 + t)) → ∀ z > 0,
    ‖sol κ F z‖ ≤ C * B * z ∧ κ * ‖sol κ F z‖ ≤ C * B ∧ (1 + z) * (κ ^ 2 * ‖sol κ F z‖) ≤ C * B ∧
    ‖dsol κ F z‖ ≤ C * B ∧ (1 + z) * (κ * ‖dsol κ F z‖) ≤ C * B ∧
    (1 + z) * (‖dsol κ F z‖ / z) ≤ C * B ∧ (1 + z) * ‖ddsol κ F z‖ ≤ C * B

/-- Resolvent identity: the solver at `κ` and at `l`. Used for measurability in the frequency. -/
def Resolvent : Prop := ∀ κ > 0, ∀ l > 0, ∀ F : ℝ → ℂ, ∀ B, ContinuousOn F (Ioi 0) →
  (∀ t > 0, ‖F t‖ ≤ B / (1 + t)) → ∀ z > 0,
    sol κ F z - sol l F z = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) * sol κ (sol l F) z ∧
    dsol κ F z - dsol l F z = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) * dsol κ (sol l F) z

/-- Linearity in the source. -/
def Linear : Prop := ∀ κ > 0, ∀ F G : ℝ → ℂ, ∀ B, ContinuousOn F (Ioi 0) → ContinuousOn G (Ioi 0) →
  (∀ t > 0, ‖F t‖ ≤ B / (1 + t)) → (∀ t > 0, ‖G t‖ ≤ B / (1 + t)) → ∀ c : ℂ, ∀ z > 0,
    sol κ (fun t => c * F t + G t) z = c * sol κ F z + sol κ G z ∧
    dsol κ (fun t => c * F t + G t) z = c * dsol κ F z + dsol κ G z

end CleanHRT.Ode
