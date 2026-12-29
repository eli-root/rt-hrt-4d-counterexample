import CleanHRT.Defs

/-!
# The overlap integral for point teeth: definitions

`shearOverlap g` is an average over one point `a, b, s, t` in each of the teeth 1, 2, 3, 4 of a
kernel `pointKernel a b s t`. In the order `b < a < s < t` the kernel is an explicit positive factor
times a function of the cross-ratio `X = (t - a)(s - b) / ((t - b)(s - a))` alone, in closed form
(`pointKernel_closed` in `Kernel.lean`).
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- `Re ((p - s)⁴ conj (p - t)⁴)` for `p = y + i z`: the angular part of the product of the shears of
two point teeth at `s` and `t`. -/
def shearNum (s t : ℝ) (p : Plane) : ℝ :=
  (p.2 ^ 4 - 6 * p.2 ^ 2 * (p.1 - s) ^ 2 + (p.1 - s) ^ 4)
      * (p.2 ^ 4 - 6 * p.2 ^ 2 * (p.1 - t) ^ 2 + (p.1 - t) ^ 4)
    + 16 * p.2 ^ 2 * (p.1 - s) * (p.1 - t) * ((p.1 - s) ^ 2 - p.2 ^ 2) * ((p.1 - t) ^ 2 - p.2 ^ 2)

/-- The integrand of (12) for four point teeth, without the constant `72 / π⁴`. -/
def kern (a b s t : ℝ) (p : Plane) : ℝ :=
  p.2 ^ 6 * shearNum s t p /
    (((p.1 - a) ^ 2 + p.2 ^ 2) ^ 2 * ((p.1 - b) ^ 2 + p.2 ^ 2) ^ 2
      * ((p.1 - s) ^ 2 + p.2 ^ 2) ^ 4 * ((p.1 - t) ^ 2 + p.2 ^ 2) ^ 4)

/-- The integral in (12) for point teeth at `a` (tooth 1), `b` (tooth 2), `s` (tooth 3) and `t`
(tooth 4), without the constant `72 / π⁴`. -/
def pointKernel (a b s t : ℝ) : ℝ := ∫ p in upper, kern a b s t p

/-- The same integrand in the coordinates `p = (t w + s) / (w + 1)`, `w = m exp (l + i θ)`. -/
def stripFun (h l θ : ℝ) : ℝ :=
  Real.sin θ ^ 6 * Real.cos (4 * θ)
    / ((Real.cosh (l + h) + Real.cos θ) ^ 2 * (Real.cosh (l - h) + Real.cos θ) ^ 2)

/-- The angular integral. -/
def angleInt (h l : ℝ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, stripFun h l θ

/-- The angular integral in closed form, divided by `π`; `x = exp (-|l + h|)`, `y = exp (-|l - h|)`. -/
def angleVal (x y : ℝ) : ℝ :=
  x ^ 2 * y ^ 2 * (7*x^7*y + 12*x^6*y^2 - 9*x^6 + 15*x^5*y^3 - 34*x^5*y + 16*x^4*y^4 - 49*x^4*y^2
    + 26*x^4 + 15*x^3*y^5 - 54*x^3*y^3 + 56*x^3*y + 12*x^2*y^6 - 49*x^2*y^4 + 66*x^2*y^2 - 24*x^2
    + 7*x*y^7 - 34*x*y^5 + 56*x*y^3 - 34*x*y - 9*y^6 + 26*y^4 - 24*y^2 + 6)
    / (4 * (1 - x * y) ^ 3)

/-- The whole integral in closed form, divided by `π`, as a function of `U = 1 / X`. -/
def crossVal (U : ℝ) : ℝ :=
  (-(48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5) * Real.log (1 - U)
    + 6 * U ^ 5 * (8 * U - 3) * Real.log U
    - 48 * U - 6 * U ^ 2 - 7 * U ^ 3 - 6 * U ^ 4 - 48 * U ^ 5) / (12 * U ^ 3)

end CleanHRT.TwoTeeth
