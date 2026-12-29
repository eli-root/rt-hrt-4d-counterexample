import TwoTeeth.Strip
import TwoTeeth.Angle
import TwoTeeth.Radial

/-!
# The kernel for point teeth, in closed form, and its sign

With the order `b < a < s < t` along the edge (teeth 2, 1, 3, 4) the kernel is an explicit positive
factor times a function of the cross-ratio `X = (t - a)(s - b) / ((t - b)(s - a))` alone. It is
positive for `X ≤ 1.2378` and negative for `1.238 ≤ X ≤ 2`.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- The cross-ratio of the point teeth `b < a < s < t`. It is `1` when `s = t`. -/
def crossRatio (a b s t : ℝ) : ℝ := (t - a) * (s - b) / ((t - b) * (s - a))

lemma one_lt_crossRatio {a b s t : ℝ} (hba : b < a) (has : a < s) (hst : s < t) :
    1 < crossRatio a b s t := by
  have h1 : 0 < (t - b) * (s - a) := mul_pos (by linarith) (by linarith)
  rw [crossRatio, one_lt_div h1]
  nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hba)]

theorem integral_angleInt {h : ℝ} (hh : 0 < h) :
    ∫ l, angleInt h l = Real.pi * crossVal (Real.exp (-2 * h)) := by
  rw [← integral_angleVal hh, ← integral_const_mul]
  apply integral_congr_ae
  have h0 : ∀ c : ℝ, ∀ᵐ l : ℝ, l ≠ c := fun c => by simp [ae_iff, measure_singleton]
  filter_upwards [h0 0, h0 (-h), h0 h] with l a b c
  exact angleInt_eq hh a (fun e => b (by linarith)) (fun e => c (by linarith))

/-- **The kernel in closed form.** -/
theorem pointKernel_closed {a b s t : ℝ} (hba : b < a) (has : a < s) (hst : s < t) :
    pointKernel a b s t = Real.pi / (16 * ((s - a) * (t - a) * (s - b) * (t - b)) ^ 2)
      * crossVal (1 / crossRatio a b s t) := by
  have hX := one_lt_crossRatio hba has hst
  have hX0 : 0 < crossRatio a b s t := by linarith
  have e : Real.exp (2 * (Real.log (crossRatio a b s t) / 2)) = crossRatio a b s t := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hX0]
  rw [pointKernel_eq hba has hst e, integral_angleInt (half_pos (Real.log_pos hX)), neg_mul,
    Real.exp_neg, e, one_div (crossRatio a b s t)]
  ring

private lemma factor_pos {a b s t : ℝ} (hba : b < a) (has : a < s) (hst : s < t) :
    0 < Real.pi / (16 * ((s - a) * (t - a) * (s - b) * (t - b)) ^ 2) := by
  have h1 : 0 < s - a := by linarith
  have h2 : 0 < t - a := by linarith
  have h3 : 0 < s - b := by linarith
  have h4 : 0 < t - b := by linarith
  have := Real.pi_pos
  positivity

/-- The kernel is positive when teeth 3 and 4 are close: cross-ratio at most `1.2378`. -/
theorem pointKernel_pos {a b s t : ℝ} (hba : b < a) (has : a < s) (hst : s < t)
    (hX : crossRatio a b s t ≤ 1.2378) : 0 < pointKernel a b s t := by
  have h1 := one_lt_crossRatio hba has hst
  rw [pointKernel_closed hba has hst]
  refine mul_pos (factor_pos hba has hst) (crossVal_pos_of_ge ?_ ?_)
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rwa [div_lt_one (by linarith)]

/-- The kernel is negative when they are not: cross-ratio from `1.238` to `2`. -/
theorem pointKernel_neg {a b s t : ℝ} (hba : b < a) (has : a < s) (hst : s < t)
    (h1 : 1.238 ≤ crossRatio a b s t) (h2 : crossRatio a b s t ≤ 2) : pointKernel a b s t < 0 := by
  rw [pointKernel_closed hba has hst]
  refine mul_neg_of_pos_of_neg (factor_pos hba has hst) (crossVal_neg_of_mem ?_ ?_)
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

end CleanHRT.TwoTeeth
