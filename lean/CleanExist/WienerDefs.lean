import CleanExist.Interface
import CleanExist.Ode

/-!
# The function space of the existence proof

`𝒜 = L¹(ℝ_k; C_b((0,∞)_z))`: Fourier transform in `y`, supremum in `z` inside the `k`-integral.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction

noncomputable section
namespace CleanHRT

abbrev HL := Ioi (0 : ℝ)
abbrev EE := HL →ᵇ ℂ
abbrev AA := Lp EE 1 (volume : Measure ℝ)

/-- The function on the half-plane with partial Fourier transform `a`. -/
def lam (a : AA) (s : Plane) : ℂ :=
  if h : 0 < s.2 then ∫ k : ℝ, Complex.exp (Complex.I * k * s.1) * (a k) ⟨s.2, h⟩ else 0

/-- Fourier side of being real valued. -/
def IsHerm (a : AA) : Prop := ∀ᵐ k : ℝ, ∀ z : HL, (a (-k)) z = (starRingEnd ℂ) ((a k) z)

/-- `U` has the first and second derivatives with the listed transforms. Second derivatives and
`U_z / z` carry the weight `1 + z`; `G` is `(1+z)(U_yy + U_zz - (2/z) U_z)`. -/
structure HasJets (U : Plane → ℝ) (jy jz jyy jyz jzz jw G : AA) : Prop where
  smooth : ContDiffOn ℝ 2 U upper
  y : ∀ s ∈ upper, ((pd 0 U s : ℝ) : ℂ) = lam jy s
  z : ∀ s ∈ upper, ((pd 1 U s : ℝ) : ℂ) = lam jz s
  yy : ∀ s ∈ upper, (((1 + s.2) * pd 0 (pd 0 U) s : ℝ) : ℂ) = lam jyy s
  yz : ∀ s ∈ upper, (((1 + s.2) * pd 0 (pd 1 U) s : ℝ) : ℂ) = lam jyz s
  zy : ∀ s ∈ upper, (((1 + s.2) * pd 1 (pd 0 U) s : ℝ) : ℂ) = lam jyz s
  zz : ∀ s ∈ upper, (((1 + s.2) * pd 1 (pd 1 U) s : ℝ) : ℂ) = lam jzz s
  w : ∀ s ∈ upper, (((1 + s.2) * (pd 1 U s / s.2) : ℝ) : ℂ) = lam jw s
  src : jyy + jzz - (2 : ℂ) • jw = G

/-- **Linear solver on the Wiener space** (the key step): the solution operator with zero edge
values has all jets bounded on `AA`, and returns classical `C²` functions. -/
def LinSolver : Prop := ∃ C : ℝ, ∃ Jy Jz Jyy Jyz Jzz Jw : AA →L[ℂ] AA,
  (∀ J ∈ [Jy, Jz, Jyy, Jyz, Jzz, Jw], ∀ G, IsHerm G → IsHerm (J G)) ∧
  ∀ G : AA, IsHerm G → ∃ U : Plane → ℝ,
    HasJets U (Jy G) (Jz G) (Jyy G) (Jyz G) (Jzz G) (Jw G) G ∧
    ∀ s ∈ upper, |U s| ≤ C * ‖G‖ * s.2

/-- **Jets of the edge data**: `e(y)/(1+z²)²` has jets in the space. -/
def DataJets : Prop := ∀ e : ℝ → ℝ, ContDiff ℝ ∞ e → HasCompactSupport e →
  ∃ jy jz jyy jyz jzz jw G : AA, (∀ j ∈ [jy, jz, jyy, jyz, jzz, jw, G], IsHerm j) ∧
    HasJets (fun s => e s.1 / (1 + s.2 ^ 2) ^ 2) jy jz jyy jyz jzz jw G

/-- Interface from the linear theory to the nonlinear problem. -/
def NonlinearFromLinear : Prop := LinSolver → DataJets → PieceA

end CleanHRT
