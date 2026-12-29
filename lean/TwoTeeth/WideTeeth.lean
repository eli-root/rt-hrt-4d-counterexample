import TwoTeeth.Average
import TwoTeeth.Plumbing

/-!
# Four wide teeth, not all of whose points are close

One tooth `|y| exp (-1/(1 - s²))`, `s = (ln |y| ± 0.32)/0.3`, on each of four strips: teeth 2 and 1
at `y < 0`, teeth 3 and 4 at `y > 0`. Some points of these teeth have cross-ratio `1.36` or more,
and there the kernel is negative (`wideTeeth_kernel_neg`), so the criterion `Close` does not apply
(`wideTeeth_not_close`). The averaged criterion `overlap_pos_of_mean` does.

1. In the coordinates `a = -exp α`, `b = -exp β`, `s = exp σ`, `t = exp τ` the exponentials in the
   weight of the mean combine to `(a b s t)⁻² / 256`. The rest is `(6/5 Q - P) / (P² Q³)`, where `P`
   and `Q` are products of two `cosh` and `P / Q` is the cross-ratio.
2. On the teeth this is at least `0.02 - 0.13 ((τ - 0.32) - (σ + 0.32) + (β - 0.32) - (α + 0.32))`
   (`log_bound`). Let `m` be the mean of the distances `τ - α` and `β - σ`, and `w` half their
   difference. Then `P = cosh² (m/2) + cosh² (w/2) - 1` and `Q ≥ cosh² (w/2)`, and the bound comes
   down to two polynomial inequalities in `m / 2` (`core`).
3. Each profile is even in the logarithm about its centre, so the linear part has mean zero, and the
   constant `0.02` is left.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- `exp (-1/(1 - s²))` for `|s| < 1`, zero elsewhere. -/
def bell (s : ℝ) : ℝ := expNegInvGlue (1 - s ^ 2)

/-- One wide tooth per strip: `|y| φ((ln |y| ± 0.32)/0.3)`, `φ = bell`; teeth 1, 2 at `y < 0` and
3, 4 at `y > 0`. -/
def wideTeeth : Fin 4 → ℝ → ℝ :=
  ![fun y => if y < 0 then |y| * bell ((Real.log |y| + 0.32) / 0.3) else 0,
    fun y => if y < 0 then |y| * bell ((Real.log |y| - 0.32) / 0.3) else 0,
    fun y => if 0 < y then |y| * bell ((Real.log |y| + 0.32) / 0.3) else 0,
    fun y => if 0 < y then |y| * bell ((Real.log |y| - 0.32) / 0.3) else 0]

namespace Wide

/-! ### Bounds for `cosh` -/

/-- Taylor's formula with a remainder. -/
lemma cosh_le_taylor {x : ℝ} (hx : |x| ≤ 1) :
    Real.cosh x ≤ 1 + x ^ 2 / 2 + 5 / 96 * x ^ 4 := by
  have h1 := (abs_le.1 (Real.exp_bound hx (n := 4) (by norm_num))).2
  have h2 := (abs_le.1 (Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 4) (by norm_num))).2
  have e : |x| ^ 4 = x ^ 4 := Even.pow_abs (by decide) x
  rw [abs_neg] at h2
  rw [e] at h1 h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [Real.cosh_eq]
  linarith

lemma cosh_sq_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.62) :
    Real.cosh x ^ 2 ≤ 1 + x ^ 2 + 3 / 8 * x ^ 4 := by
  have h2 := cosh_le_taylor (x := x) (by rw [abs_of_nonneg h0]; linarith)
  refine (pow_le_pow_left₀ (Real.cosh_pos x).le h2 2).trans ?_
  have h3 : x ^ 2 ≤ 0.3844 := by nlinarith
  have h4 : 0 ≤ x ^ 4 * (1 / 48 - 5 / 96 * x ^ 2 - 25 / 9216 * (x ^ 2) ^ 2) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg x]
  nlinarith

lemma le_cosh_sq (x : ℝ) : 1 + x ^ 2 ≤ Real.cosh x ^ 2 := by
  rw [Real.cosh_sq, add_comm]
  have h : |x| ≤ |Real.sinh x| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg x)
  linarith [sq_le_sq.2 h]

/-! ### The pointwise bound -/

/-- The inequality for the point `x = m / 2`, `m` the mean distance; `P`, `Q` are the products of
two `cosh` in the numerator and the denominator of the cross-ratio. -/
lemma core {x M c P Q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.62) (hM1 : 1 + x ^ 2 ≤ M)
    (hM2 : M ≤ 1 + x ^ 2 + 3 / 8 * x ^ 4) (hc1 : 1 ≤ c) (hc2 : c ≤ 2 * M - 1)
    (hP : P = (2 * M - 1 + c) / 2) (hQ1 : (1 + c) / 2 ≤ Q) (hQ2 : Q ≤ 1.093) :
    (0.1864 - 0.52 * x) * (P ^ 2 * Q ^ 3) ≤ 6 / 5 * Q - P := by
  have hP0 : 1 + x ^ 2 ≤ P := by linarith
  have hP1 : 1 ≤ P := by nlinarith
  have hQ0 : 1 ≤ Q := by linarith
  rcases le_total 0 (0.1864 - 0.52 * x) with hL | hL
  · have hx2 : x ≤ 1864 / 5200 := by linarith
    obtain ⟨R, hR⟩ : ∃ R, R = 2.1 * x ^ 2 := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    have hx3 : x ^ 2 ≤ 0.1286 := by nlinarith
    have hR1 : R ≤ 0.2701 := by linarith
    have hMR : M ≤ 1 + R / 2 := by nlinarith [sq_nonneg x]
    have hPR : P ≤ 1 + R := by linarith
    obtain ⟨q, hq⟩ : ∃ q, q = (1 + c) / 2 := ⟨_, rfl⟩
    rw [← hq] at hQ1
    have hq0 : 1 ≤ q := by linarith
    have hqR : q ≤ 1 + R / 2 := by linarith
    -- from `Q` down to `q`
    have s1 : (0.1864 - 0.52 * x) * P ^ 2 * (Q ^ 2 + Q * q + q ^ 2) ≤ 6 / 5 := by
      have a1 : P ^ 2 ≤ 1.2701 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have a2 : Q ^ 2 + Q * q + q ^ 2 ≤ 3 * 1.093 ^ 2 := by nlinarith
      have a3 : (0.1864 - 0.52 * x) * P ^ 2 ≤ 0.1864 * 1.2701 ^ 2 :=
        mul_le_mul (by linarith) a1 (by positivity) (by norm_num)
      have a4 : 0 ≤ Q ^ 2 + Q * q + q ^ 2 := by positivity
      refine (mul_le_mul a3 a2 a4 (by norm_num)).trans (by norm_num)
    have s2 : (0.1864 - 0.52 * x) * (P ^ 2 * Q ^ 3) - 6 / 5 * Q
        ≤ (0.1864 - 0.52 * x) * (P ^ 2 * q ^ 3) - 6 / 5 * q := by
      have := mul_nonneg (sub_nonneg.2 hQ1) (sub_nonneg.2 s1)
      linarith
    -- from `P`, `q` to `R`
    have s3 : P ^ 2 * q ^ 3 ≤ (1 + R) ^ 2 * (1 + R / 2) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hPR 2) (pow_le_pow_left₀ (by linarith) hqR 3)
        (by positivity) (by positivity)
    have s4 : (1 + R) ^ 2 * (1 + R / 2) ^ 3 ≤ 1 + 7 / 2 * R + 6 * R ^ 2 := by
      have : 0 ≤ R ^ 2 * (5 / 4 - 25 / 8 * R - R ^ 2 - 1 / 8 * R ^ 3) := by
        refine mul_nonneg (by positivity) ?_
        have b2 : R ^ 2 ≤ R := by nlinarith
        have b3 : R ^ 3 ≤ R := pow_le_of_le_one hR0 (by linarith) (by norm_num)
        linarith
      linarith
    have s5 : (0.1864 - 0.52 * x) * (1 + 7 / 2 * R + 6 * R ^ 2) ≤ 1 / 5 - R / 2 := by
      rw [hR]
      have hy : 0 ≤ 1864 / 5200 - x := by linarith
      have hB := fun j k : ℕ => mul_nonneg (pow_nonneg hx0 j) (pow_nonneg hy k)
      linarith [hB 0 5, hB 1 4, hB 2 3, hB 3 2, hB 4 1, hB 5 0]
    have s6 := mul_le_mul_of_nonneg_left (s3.trans s4) hL
    linarith
  · have hx2 : 1864 / 5200 ≤ x := by linarith
    have t1 : (1 + x ^ 2) ^ 2 ≤ P ^ 2 * Q ^ 3 := by
      have a1 : (1 + x ^ 2) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hP0 2
      have a2 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ0
      exact a1.trans (le_mul_of_one_le_right (by positivity) a2)
    have t2 := mul_le_mul_of_nonpos_left t1 hL
    have t3 : (0.1864 - 0.52 * x) * (1 + x ^ 2) ^ 2 ≤ 1 / 5 - x ^ 2 - 3 / 8 * x ^ 4 := by
      have hz : 0 ≤ x - 1864 / 5200 := by linarith
      have hy : 0 ≤ 0.62 - x := by linarith
      have hB := fun j k : ℕ => mul_nonneg (pow_nonneg hz j) (pow_nonneg hy k)
      linarith [hB 0 5, hB 1 4, hB 2 3, hB 3 2, hB 4 1, hB 5 0]
    linarith

lemma cosh_mul_cosh (x y : ℝ) :
    Real.cosh x * Real.cosh y = (Real.cosh (x + y) + Real.cosh (x - y)) / 2 := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

lemma cosh_le_of_abs_le {x : ℝ} (hx : |x| ≤ 0.3) : Real.cosh x ≤ 1.0454218751 := by
  have h1 : Real.cosh x ≤ Real.cosh 0.3 :=
    Real.cosh_le_cosh.2 (hx.trans (le_abs_self _))
  have h2 := cosh_le_taylor (x := 0.3) (by rw [abs_of_nonneg] <;> norm_num)
  refine (h1.trans h2).trans (by norm_num)

/-- The pointwise bound in logarithmic coordinates `a = -exp α`, `b = -exp β`, `s = exp σ`,
`t = exp τ`: `(6/5 Q - P) / (P² Q³)` is at least a linear function that is odd about the centres of
the teeth, up to the constant `0.02`. -/
lemma log_bound {α β σ τ : ℝ} (hα : α ∈ Icc (-0.62 : ℝ) (-0.02)) (hβ : β ∈ Icc (0.02 : ℝ) 0.62)
    (hσ : σ ∈ Icc (-0.62 : ℝ) (-0.02)) (hτ : τ ∈ Icc (0.02 : ℝ) 0.62) :
    (0.02 - 0.13 * ((τ - 0.32) - (σ + 0.32) + (β - 0.32) - (α + 0.32)))
      * ((Real.cosh ((τ - α) / 2) * Real.cosh ((β - σ) / 2)) ^ 2
        * (Real.cosh ((τ - β) / 2) * Real.cosh ((σ - α) / 2)) ^ 3)
      ≤ 6 / 5 * (Real.cosh ((τ - β) / 2) * Real.cosh ((σ - α) / 2))
        - Real.cosh ((τ - α) / 2) * Real.cosh ((β - σ) / 2) := by
  obtain ⟨a1, a2⟩ := hα
  obtain ⟨b1, b2⟩ := hβ
  obtain ⟨s1, s2⟩ := hσ
  obtain ⟨t1, t2⟩ := hτ
  have hx0 : 0 ≤ (τ - σ + β - α) / 4 := by linarith
  have hx1 : (τ - σ + β - α) / 4 ≤ 0.62 := by linarith
  have e1 : Real.cosh ((τ - σ + β - α) / 2) = 2 * Real.cosh ((τ - σ + β - α) / 4) ^ 2 - 1 := by
    rw [show (τ - σ + β - α) / 2 = 2 * ((τ - σ + β - α) / 4) by ring, Real.cosh_two_mul,
      Real.sinh_sq]
    ring
  have h := core (c := Real.cosh ((τ - α - β + σ) / 2))
    (P := Real.cosh ((τ - α) / 2) * Real.cosh ((β - σ) / 2))
    (Q := Real.cosh ((τ - β) / 2) * Real.cosh ((σ - α) / 2)) hx0 hx1
    (le_cosh_sq _) (cosh_sq_le hx0 hx1) (Real.one_le_cosh _) ?_ ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) h
    ring
  · rw [← e1, Real.cosh_le_cosh, abs_le, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rw [← e1, cosh_mul_cosh]
    congr 3 <;> ring
  · rw [cosh_mul_cosh, show (τ - β) / 2 + (σ - α) / 2 = (τ - α - β + σ) / 2 by ring]
    linarith [Real.one_le_cosh ((τ - β) / 2 - (σ - α) / 2)]
  · have c1 := cosh_le_of_abs_le (x := (τ - β) / 2) (by rw [abs_le]; constructor <;> linarith)
    have c2 := cosh_le_of_abs_le (x := (σ - α) / 2) (by rw [abs_le]; constructor <;> linarith)
    refine (mul_le_mul c1 c2 (Real.cosh_pos _).le (by norm_num)).trans (by norm_num)

lemma exp_add_exp (u v : ℝ) :
    Real.exp u + Real.exp v = 2 * Real.exp ((u + v) / 2) * Real.cosh ((u - v) / 2) := by
  rw [Real.cosh_eq, mul_comm 2, mul_assoc, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 2 <;> ring

/-- The pointwise bound for the integrand of `overlap_pos_of_mean`. -/
lemma weight_ge {a b s t : ℝ} (ha : a < 0) (hb : b < 0) (hs : 0 < s) (ht : 0 < t)
    (hα : Real.log |a| ∈ Icc (-0.62 : ℝ) (-0.02)) (hβ : Real.log |b| ∈ Icc (0.02 : ℝ) 0.62)
    (hσ : Real.log |s| ∈ Icc (-0.62 : ℝ) (-0.02)) (hτ : Real.log |t| ∈ Icc (0.02 : ℝ) 0.62) :
    (0.02 - 0.13 * ((Real.log |t| - 0.32) - (Real.log |s| + 0.32) + (Real.log |b| - 0.32)
        - (Real.log |a| + 0.32))) / (256 * (a * b * s * t) ^ 2)
      ≤ (6 / 5 - crossRatio a b s t) / ((s - a) * (t - a) * (s - b) * (t - b)) ^ 2 := by
  have H := log_bound hα hβ hσ hτ
  have ea : a = -Real.exp (Real.log |a|) := by
    rw [Real.exp_log (abs_pos.2 ha.ne), abs_of_neg ha, neg_neg]
  have eb : b = -Real.exp (Real.log |b|) := by
    rw [Real.exp_log (abs_pos.2 hb.ne), abs_of_neg hb, neg_neg]
  have es : s = Real.exp (Real.log |s|) := by
    rw [Real.exp_log (abs_pos.2 hs.ne'), abs_of_pos hs]
  have et : t = Real.exp (Real.log |t|) := by
    rw [Real.exp_log (abs_pos.2 ht.ne'), abs_of_pos ht]
  generalize Real.log |a| = α at *
  generalize Real.log |b| = β at *
  generalize Real.log |s| = σ at *
  generalize Real.log |t| = τ at *
  subst ea eb es et
  -- `E` collects all exponentials
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((α + β + σ + τ) / 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have e1 : (Real.exp τ - -Real.exp α) * (Real.exp σ - -Real.exp β)
      = 4 * E * (Real.cosh ((τ - α) / 2) * Real.cosh ((β - σ) / 2)) := by
    rw [sub_neg_eq_add, sub_neg_eq_add, exp_add_exp, add_comm (Real.exp σ), exp_add_exp, hE,
      show (α + β + σ + τ) / 2 = (τ + α) / 2 + (β + σ) / 2 by ring, Real.exp_add]
    ring
  have e2 : (Real.exp τ - -Real.exp β) * (Real.exp σ - -Real.exp α)
      = 4 * E * (Real.cosh ((τ - β) / 2) * Real.cosh ((σ - α) / 2)) := by
    rw [sub_neg_eq_add, sub_neg_eq_add, exp_add_exp, exp_add_exp, hE,
      show (α + β + σ + τ) / 2 = (τ + β) / 2 + (σ + α) / 2 by ring, Real.exp_add]
    ring
  have e3 : -Real.exp α * -Real.exp β * Real.exp σ * Real.exp τ = E ^ 2 := by
    rw [hE, ← Real.exp_natCast_mul, neg_mul_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have e4 : (Real.exp σ - -Real.exp α) * (Real.exp τ - -Real.exp α) * (Real.exp σ - -Real.exp β)
      * (Real.exp τ - -Real.exp β) = ((Real.exp τ - -Real.exp α) * (Real.exp σ - -Real.exp β))
        * ((Real.exp τ - -Real.exp β) * (Real.exp σ - -Real.exp α)) := by ring
  unfold crossRatio
  rw [e4, e1, e2, e3]
  have hP : 0 < Real.cosh ((τ - α) / 2) * Real.cosh ((β - σ) / 2) :=
    mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hQ : 0 < Real.cosh ((τ - β) / 2) * Real.cosh ((σ - α) / 2) :=
    mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  generalize Real.cosh ((τ - α) / 2) * Real.cosh ((β - σ) / 2) = P at *
  generalize Real.cosh ((τ - β) / 2) * Real.cosh ((σ - α) / 2) = Q at *
  generalize (0.02 - 0.13 * ((τ - 0.32) - (σ + 0.32) + (β - 0.32) - (α + 0.32)) : ℝ) = L at *
  have e5 : (6 / 5 - 4 * E * P / (4 * E * Q)) / (4 * E * P * (4 * E * Q)) ^ 2
      = (6 / 5 * Q - P) / (P ^ 2 * Q ^ 3) / (256 * (E ^ 2) ^ 2) := by
    field_simp
    ring
  rw [e5]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rwa [le_div_iff₀ (by positivity)]

/-! ### One tooth -/

lemma bell_nonneg (s : ℝ) : 0 ≤ bell s := expNegInvGlue.nonneg _

lemma bell_neg (s : ℝ) : bell (-s) = bell s := by rw [bell, bell, neg_sq]

lemma bell_contDiff : ContDiff ℝ ∞ bell :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.pow 2))

lemma bell_pos_iff (s : ℝ) : 0 < bell s ↔ |s| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, (bell_nonneg s).lt_iff_ne', ne_eq, bell,
    expNegInvGlue.zero_iff_nonpos, not_le, sub_pos]

lemma bell_le (s : ℝ) : bell s ≤ Real.exp (-1) := by
  have h : bell s ≤ expNegInvGlue 1 := expNegInvGlue.monotone (by nlinarith [sq_nonneg s])
  refine h.trans_eq ?_
  simp [expNegInvGlue]

/-- A tooth at `y > 0`, with centre `exp (-c)`. -/
def pos (c y : ℝ) : ℝ := if 0 < y then |y| * bell ((Real.log |y| + c) / 0.3) else 0

lemma pos_nonneg (c y : ℝ) : 0 ≤ pos c y := by
  unfold pos
  split_ifs
  · exact mul_nonneg (abs_nonneg _) (bell_nonneg _)
  · exact le_rfl

lemma pos_pos_iff (c y : ℝ) :
    0 < pos c y ↔ y ∈ Ioo (Real.exp (-c - 0.3)) (Real.exp (-c + 0.3)) := by
  unfold pos
  split_ifs with h
  · rw [mul_pos_iff_of_pos_left (abs_pos.2 h.ne'), bell_pos_iff, abs_div,
      div_lt_one (by norm_num), abs_of_pos (show (0 : ℝ) < 0.3 by norm_num), abs_lt, abs_of_pos h,
      mem_Ioo, ← Real.lt_log_iff_exp_lt h, ← Real.log_lt_iff_lt_exp h]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · refine ⟨fun h1 => absurd h1 (lt_irrefl _), fun h1 => absurd ((Real.exp_pos _).trans h1.1) h⟩

lemma pos_eq_zero {c y : ℝ} (h : y ∉ Ioo (Real.exp (-c - 0.3)) (Real.exp (-c + 0.3))) :
    pos c y = 0 := by
  rw [← pos_pos_iff, not_lt] at h
  exact le_antisymm h (pos_nonneg c y)

lemma pos_le_one {c : ℝ} (hc : -0.7 ≤ c) (y : ℝ) : pos c y ≤ 1 := by
  by_cases h : y ∈ Ioo (Real.exp (-c - 0.3)) (Real.exp (-c + 0.3))
  · have h0 : 0 < y := (Real.exp_pos _).trans h.1
    rw [pos, ite_eq_left h0, abs_of_pos h0]
    calc y * bell _ ≤ Real.exp (-c + 0.3) * Real.exp (-1) :=
          mul_le_mul h.2.le (bell_le _) (bell_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-c + 0.3 + -1) := (Real.exp_add _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  · rw [pos_eq_zero h]
    exact zero_le_one

lemma pos_contDiff (c : ℝ) : ContDiff ℝ ∞ (pos c) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge y (Real.exp (-c - 0.3)) with h | h
  · -- zero near `y`
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact pos_eq_zero fun hx' => absurd hx'.1 (not_lt.2 (le_of_lt hx))
  · have h0 : 0 < y := (Real.exp_pos _).trans_le h
    have h1 : ContDiffAt ℝ ∞ (fun x => x * bell ((Real.log x + c) / 0.3)) y := by
      have hl : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.2 h0.ne'
      exact contDiffAt_id.mul
        (bell_contDiff.contDiffAt.comp y ((hl.add contDiffAt_const).div_const _))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h0] with x hx
    have hx : 0 < x := hx
    rw [pos, ite_eq_left hx, abs_of_pos hx]

lemma tsupport_pos {c y : ℝ} (hy : y ∈ tsupport (pos c)) :
    y ∈ Icc (Real.exp (-c - 0.3)) (Real.exp (-c + 0.3)) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc hy
  by_contra h
  exact hx (pos_eq_zero fun h' => h (Ioo_subset_Icc_self h'))

lemma tsupport_neg {c y : ℝ} (hy : y ∈ tsupport fun y => pos c (-y)) :
    -y ∈ Icc (Real.exp (-c - 0.3)) (Real.exp (-c + 0.3)) := by
  refine closure_minimal (t := Neg.neg ⁻¹' Icc (Real.exp (-c - 0.3)) (Real.exp (-c + 0.3)))
    (fun x hx => ?_) (isClosed_Icc.preimage continuous_neg) hy
  by_contra h
  exact hx (pos_eq_zero fun h' => h (Ioo_subset_Icc_self h'))

/-! ### The integrals over one tooth -/

/-- The profile in the coordinate `log y`. -/
def prof (c u : ℝ) : ℝ := bell ((u + c) / 0.3)

lemma prof_continuous (c : ℝ) : Continuous (prof c) :=
  bell_contDiff.continuous.comp (by fun_prop)

lemma prof_compact (c : ℝ) : HasCompactSupport (prof c) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -c - 0.3) (b := -c + 0.3)) fun u hu => ?_
  by_contra h
  have h1 := (bell_pos_iff _).1 ((bell_nonneg _).lt_of_ne' h)
  rw [abs_div, div_lt_one (by norm_num), abs_of_pos (show (0 : ℝ) < 0.3 by norm_num), abs_lt] at h1
  exact hu ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma prof_integral_pos (c : ℝ) : 0 < ∫ u, prof c u := by
  refine (prof_continuous c).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := -c)
    (prof_compact c) (fun u => bell_nonneg _) ?_
  exact ((bell_pos_iff _).2 (by norm_num)).ne'

/-- The profile times the distance from its centre. -/
def mom (c u : ℝ) : ℝ := prof c u * (u + c)

/-- The profile is even about its centre. -/
lemma mom_integral (c : ℝ) : ∫ u, mom c u = 0 := by
  have h1 : ∫ u, mom c u = ∫ u, bell (u / 0.3) * u := by
    rw [← integral_sub_right_eq_self (mom c) c]
    simp only [mom, prof, sub_add_cancel]
  have h2 : ∫ u, bell (u / 0.3) * u = -∫ u, bell (u / 0.3) * u := by
    rw [← integral_neg]
    conv_lhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [neg_div, bell_neg, mul_neg]
  rw [h1]
  linarith

/-- `g / y²`, the tooth with the weight that remains. -/
def wt (c y : ℝ) : ℝ := pos c y / y ^ 2

/-- The same times the logarithmic distance from the centre. -/
def mt (c y : ℝ) : ℝ := pos c y / y ^ 2 * (Real.log |y| + c)

lemma wt_eq (c : ℝ) : wt c = (Ioi (0 : ℝ)).indicator fun y => y⁻¹ • prof c (Real.log y) := by
  ext y
  by_cases h : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 h), wt, pos, ite_eq_left h, abs_of_pos h, prof, smul_eq_mul]
    field_simp
  · rw [indicator_of_notMem (by simpa using h), wt, pos, ite_eq_right h, zero_div]

lemma mt_eq (c : ℝ) : mt c = (Ioi (0 : ℝ)).indicator
    fun y => y⁻¹ • mom c (Real.log y) := by
  ext y
  by_cases h : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 h), mt, pos, ite_eq_left h, abs_of_pos h, mom, prof,
      smul_eq_mul]
    field_simp
  · rw [indicator_of_notMem (by simpa using h), mt, pos, ite_eq_right h, zero_div, zero_mul]

lemma wt_integrable (c : ℝ) : Integrable (wt c) := by
  rw [wt_eq, integrable_indicator_iff measurableSet_Ioi, integrableOn_comp_log_Ioi_zero]
  exact (prof_continuous c).integrable_of_hasCompactSupport (prof_compact c)

lemma mt_integrable (c : ℝ) : Integrable (mt c) := by
  rw [mt_eq, integrable_indicator_iff measurableSet_Ioi, integrableOn_comp_log_Ioi_zero]
  exact ((prof_continuous c).mul (by fun_prop)).integrable_of_hasCompactSupport
    (prof_compact c).mul_right

lemma wt_integral_pos (c : ℝ) : 0 < ∫ y, wt c y := by
  rw [wt_eq, integral_indicator measurableSet_Ioi, integral_comp_log_Ioi_zero]
  exact prof_integral_pos c

lemma mt_integral (c : ℝ) : ∫ y, mt c y = 0 := by
  rw [mt_eq, integral_indicator measurableSet_Ioi, integral_comp_log_Ioi_zero]
  exact mom_integral c

/-! ### The four teeth -/

lemma wide0 : wideTeeth 0 = fun y => pos 0.32 (-y) := by
  ext y
  simp only [wideTeeth, pos, Matrix.cons_val_zero, abs_neg, Left.neg_pos_iff]

lemma wide1 : wideTeeth 1 = fun y => pos (-0.32) (-y) := by
  ext y
  simp only [wideTeeth, pos, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg, Left.neg_pos_iff,
    sub_eq_add_neg]

lemma wide2 : wideTeeth 2 = pos 0.32 := by
  ext y
  simp only [wideTeeth, pos, Matrix.cons_val]

lemma wide3 : wideTeeth 3 = pos (-0.32) := by
  ext y
  simp only [wideTeeth, pos, Matrix.cons_val, sub_eq_add_neg]

/-- Tooth 1 lies in `(-1, 0)`. -/
lemma mem0 {y : ℝ} (hy : y ∈ tsupport (wideTeeth 0)) : -1 < y ∧ y < 0 := by
  rw [wide0] at hy
  have h := tsupport_neg hy
  have h1 := Real.exp_pos (-0.32 - 0.3)
  have h2 : Real.exp (-0.32 + 0.3) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  constructor <;> linarith [h.1, h.2]

/-- Tooth 2 lies in `(-∞, -1)`. -/
lemma mem1 {y : ℝ} (hy : y ∈ tsupport (wideTeeth 1)) : y < -1 := by
  rw [wide1] at hy
  have h := tsupport_neg hy
  have h2 : 1 < Real.exp (- -0.32 - 0.3) := Real.one_lt_exp_iff.2 (by norm_num)
  linarith [h.1]

/-- Tooth 3 lies in `(0, 1)`. -/
lemma mem2 {y : ℝ} (hy : y ∈ tsupport (wideTeeth 2)) : 0 < y ∧ y < 1 := by
  rw [wide2] at hy
  have h := tsupport_pos hy
  have h1 := Real.exp_pos (-0.32 - 0.3)
  have h2 : Real.exp (-0.32 + 0.3) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  constructor <;> linarith [h.1, h.2]

/-- Tooth 4 lies in `(1, ∞)`. -/
lemma mem3 {y : ℝ} (hy : y ∈ tsupport (wideTeeth 3)) : 1 < y := by
  rw [wide3] at hy
  have h := tsupport_pos hy
  have h2 : 1 < Real.exp (- -0.32 - 0.3) := Real.one_lt_exp_iff.2 (by norm_num)
  linarith [h.1]

lemma neg_single (c : ℝ) : IsSingleTooth fun y => pos c (-y) := by
  refine ⟨-Real.exp (-c + 0.3), -Real.exp (-c - 0.3),
    neg_lt_neg (Real.exp_lt_exp.2 (by linarith)), fun y => ?_⟩
  rw [pos_pos_iff, mem_Ioo, mem_Ioo, lt_neg, neg_lt, and_comm]

lemma pos_single (c : ℝ) : IsSingleTooth (pos c) :=
  ⟨_, _, Real.exp_lt_exp.2 (by linarith), pos_pos_iff c⟩

end Wide

open Wide

/-- The four profiles are admissible: smooth, of compact support, with values in `[0, 1]` and
separated supports. -/
theorem wideTeeth_teeth : Teeth wideTeeth := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact wide0 ▸ (pos_contDiff _).comp contDiff_neg
    · exact wide1 ▸ (pos_contDiff _).comp contDiff_neg
    · exact wide2 ▸ pos_contDiff _
    · exact wide3 ▸ pos_contDiff _
  · have hn (c : ℝ) : HasCompactSupport fun y => pos c (-y) :=
      (isCompact_Icc (a := -Real.exp (-c + 0.3)) (b := -Real.exp (-c - 0.3))).of_isClosed_subset
        (isClosed_tsupport _) fun y hy => by
          have h := tsupport_neg hy
          constructor <;> linarith [h.1, h.2]
    have hp (c : ℝ) : HasCompactSupport (pos c) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) fun y hy => tsupport_pos hy
    intro i
    fin_cases i
    · exact wide0 ▸ hn _
    · exact wide1 ▸ hn _
    · exact wide2 ▸ hp _
    · exact wide3 ▸ hp _
  · intro i y
    fin_cases i
    · exact wide0 ▸ pos_nonneg _ _
    · exact wide1 ▸ pos_nonneg _ _
    · exact wide2 ▸ pos_nonneg _ _
    · exact wide3 ▸ pos_nonneg _ _
  · intro i y
    fin_cases i
    · exact wide0 ▸ pos_le_one (by norm_num) _
    · exact wide1 ▸ pos_le_one (by norm_num) _
    · exact wide2 ▸ pos_le_one (by norm_num) _
    · exact wide3 ▸ pos_le_one (by norm_num) _
  · have key : ∀ i j : Fin 4, i < j →
        Disjoint (tsupport (wideTeeth i)) (tsupport (wideTeeth j)) := by
      intro i j hij
      rw [disjoint_left]
      intro y hi hj
      fin_cases i <;> fin_cases j <;> simp at hij
      · linarith [mem0 hi, mem1 hj]
      · linarith [mem0 hi, mem2 hj]
      · linarith [mem0 hi, mem3 hj]
      · linarith [mem1 hi, mem2 hj]
      · linarith [mem1 hi, mem3 hj]
      · linarith [mem2 hi, mem3 hj]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [key i j h, (key j i h).symm]

/-- Each profile is positive exactly on one open interval. -/
theorem wideTeeth_single (i : Fin 4) : IsSingleTooth (wideTeeth i) := by
  fin_cases i
  · exact wide0 ▸ neg_single _
  · exact wide1 ▸ neg_single _
  · exact wide2 ▸ pos_single _
  · exact wide3 ▸ pos_single _

/-- The order along the edge is 2, 1, 3, 4. -/
theorem wideTeeth_order : ∀ b ∈ tsupport (wideTeeth 1), ∀ a ∈ tsupport (wideTeeth 0),
    ∀ s ∈ tsupport (wideTeeth 2), ∀ t ∈ tsupport (wideTeeth 3), b < a ∧ a < s ∧ s < t := by
  intro b hb a ha s hs t ht
  have h0 := mem0 ha
  have h1 := mem1 hb
  have h2 := mem2 hs
  have h3 := mem3 ht
  refine ⟨?_, ?_, ?_⟩ <;> linarith

namespace Wide

lemma log_mem {c y : ℝ} (h : pos c y ≠ 0) :
    0 < y ∧ Real.log |y| ∈ Icc (-c - 0.3) (-c + 0.3) := by
  have h1 := (pos_pos_iff c y).1 ((pos_nonneg c y).lt_of_ne' h)
  have h0 : 0 < y := (Real.exp_pos _).trans h1.1
  rw [abs_of_pos h0]
  exact ⟨h0, ((Real.lt_log_iff_exp_lt h0).2 h1.1).le, ((Real.log_lt_iff_lt_exp h0).2 h1.2).le⟩

/-- The lower bound for the integrand of the mean, a sum of five products of functions of one
variable. -/
def low (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  1 / 256 * (0.02 * (wt 0.32 (-q.1) * (wt (-0.32) (-q.2.1)
        * (wt 0.32 q.2.2.1 * wt (-0.32) q.2.2.2)))
    - 0.13 * (wt 0.32 (-q.1) * (wt (-0.32) (-q.2.1) * (wt 0.32 q.2.2.1 * mt (-0.32) q.2.2.2))
      - wt 0.32 (-q.1) * (wt (-0.32) (-q.2.1) * (mt 0.32 q.2.2.1 * wt (-0.32) q.2.2.2))
      + wt 0.32 (-q.1) * (mt (-0.32) (-q.2.1) * (wt 0.32 q.2.2.1 * wt (-0.32) q.2.2.2))
      - mt 0.32 (-q.1) * (wt (-0.32) (-q.2.1) * (wt 0.32 q.2.2.1 * wt (-0.32) q.2.2.2))))

lemma low_le (q : ℝ × ℝ × ℝ × ℝ) :
    low q ≤ wideTeeth 0 q.1 * wideTeeth 1 q.2.1 * wideTeeth 2 q.2.2.1 * wideTeeth 3 q.2.2.2
      * ((6 / 5 - crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
        / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2) := by
  obtain ⟨a, b, s, t⟩ := q
  rw [wide0, wide1, wide2, wide3]
  simp only
  have e : low (a, b, s, t) = pos 0.32 (-a) * pos (-0.32) (-b) * pos 0.32 s * pos (-0.32) t
      * ((0.02 - 0.13 * ((Real.log |t| - 0.32) - (Real.log |s| + 0.32) + (Real.log |b| - 0.32)
        - (Real.log |a| + 0.32))) / (256 * (a * b * s * t) ^ 2)) := by
    simp only [low, wt, mt, abs_neg]
    ring
  rw [e]
  by_cases h : pos 0.32 (-a) * pos (-0.32) (-b) * pos 0.32 s * pos (-0.32) t = 0
  · rw [h, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (mul_nonneg (pos_nonneg _ _)
    (pos_nonneg _ _)) (pos_nonneg _ _)) (pos_nonneg _ _))
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨ha, hb⟩, hs⟩, ht⟩ := h
  obtain ⟨a0, a1, a2⟩ := log_mem ha
  obtain ⟨b0, b1, b2⟩ := log_mem hb
  obtain ⟨s0, s1, s2⟩ := log_mem hs
  obtain ⟨t0, t1, t2⟩ := log_mem ht
  rw [abs_neg] at a1 a2 b1 b2
  exact weight_ge (neg_pos.1 a0) (neg_pos.1 b0) s0 t0
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- Four of the five products have mean zero. -/
lemma comb_integral {f₀ f₁ f₂ f₃ f₄ : ℝ × ℝ × ℝ × ℝ → ℝ} (h₀ : Integrable f₀) (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (e₁ : ∫ q, f₁ q = 0)
    (e₂ : ∫ q, f₂ q = 0) (e₃ : ∫ q, f₃ q = 0) (e₄ : ∫ q, f₄ q = 0) :
    (Integrable fun q => 1 / 256 * (0.02 * f₀ q - 0.13 * (f₁ q - f₂ q + f₃ q - f₄ q))) ∧
      ∫ q, 1 / 256 * (0.02 * f₀ q - 0.13 * (f₁ q - f₂ q + f₃ q - f₄ q))
        = 1 / 256 * (0.02 * ∫ q, f₀ q) := by
  have j₁ : Integrable fun q => f₁ q - f₂ q := h₁.sub h₂
  have j₂ : Integrable fun q => f₁ q - f₂ q + f₃ q := j₁.add h₃
  have j₃ : Integrable fun q => f₁ q - f₂ q + f₃ q - f₄ q := j₂.sub h₄
  refine ⟨((h₀.const_mul _).sub (j₃.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub (h₀.const_mul _) (j₃.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub j₂ h₄, integral_add j₁ h₃, integral_sub h₁ h₂, e₁, e₂, e₃, e₄]
  ring

lemma low_integral : Integrable low ∧ 0 < ∫ q, low q := by
  have W := wt_integrable
  have M := mt_integrable
  have W' (c) : Integrable fun y => wt c (-y) := (W c).comp_neg
  have M' (c) : Integrable fun y => mt c (-y) := (M c).comp_neg
  have z' (c) : ∫ y, mt c (-y) = 0 := (integral_neg_eq_self (mt c) volume).trans (mt_integral c)
  have p' (c) : 0 < ∫ y, wt c (-y) :=
    (wt_integral_pos c).trans_eq (integral_neg_eq_self (wt c) volume).symm
  have e₀ := Fubini.quad_integral (fun y => wt 0.32 (-y)) (fun y => wt (-0.32) (-y)) (wt 0.32)
    (wt (-0.32))
  have e₁ := Fubini.quad_integral (fun y => wt 0.32 (-y)) (fun y => wt (-0.32) (-y)) (wt 0.32)
    (mt (-0.32))
  have e₂ := Fubini.quad_integral (fun y => wt 0.32 (-y)) (fun y => wt (-0.32) (-y)) (mt 0.32)
    (wt (-0.32))
  have e₃ := Fubini.quad_integral (fun y => wt 0.32 (-y)) (fun y => mt (-0.32) (-y)) (wt 0.32)
    (wt (-0.32))
  have e₄ := Fubini.quad_integral (fun y => mt 0.32 (-y)) (fun y => wt (-0.32) (-y)) (wt 0.32)
    (wt (-0.32))
  rw [mt_integral] at e₁ e₂
  rw [z'] at e₃ e₄
  simp only [mul_zero, zero_mul] at e₁ e₂ e₃ e₄
  have H := comb_integral (Fubini.quad_integrable (W' 0.32) (W' (-0.32)) (W 0.32) (W (-0.32)))
    (Fubini.quad_integrable (W' 0.32) (W' (-0.32)) (W 0.32) (M (-0.32)))
    (Fubini.quad_integrable (W' 0.32) (W' (-0.32)) (M 0.32) (W (-0.32)))
    (Fubini.quad_integrable (W' 0.32) (M' (-0.32)) (W 0.32) (W (-0.32)))
    (Fubini.quad_integrable (M' 0.32) (W' (-0.32)) (W 0.32) (W (-0.32))) e₁ e₂ e₃ e₄
  refine ⟨H.1, ?_⟩
  refine lt_of_lt_of_eq ?_ H.2.symm
  rw [e₀]
  have p1 := p' 0.32
  have p2 := p' (-0.32)
  have p3 := wt_integral_pos 0.32
  have p4 := wt_integral_pos (-0.32)
  positivity

end Wide

/-- The integral in (12) is positive for these teeth. -/
theorem wideTeeth_overlap_pos : 0 < shearOverlap wideTeeth := by
  refine overlap_pos_of_mean wideTeeth_teeth wideTeeth_order (low_integral.2.trans_le ?_)
  exact integral_mono low_integral.1 (mean_integrable wideTeeth_teeth wideTeeth_order) low_le

/-- The violation for four wide single teeth, not all of whose cross-ratios are close to 1. -/
theorem wideTeeth_violates : Violates wideTeeth :=
  violates_of_overlap_pos _ wideTeeth_teeth wideTeeth_overlap_pos

/-! ### These teeth are not close in the sense of `Close` -/

/-- The kernel is negative at some points of the four teeth. -/
theorem wideTeeth_kernel_neg : ∃ a ∈ tsupport (wideTeeth 0), ∃ b ∈ tsupport (wideTeeth 1),
    ∃ s ∈ tsupport (wideTeeth 2), ∃ t ∈ tsupport (wideTeeth 3), pointKernel a b s t < 0 := by
  have hm {c u : ℝ} (h1 : -c - 0.3 < u) (h2 : u < -c + 0.3) : pos c (Real.exp u) ≠ 0 :=
    ((pos_pos_iff _ _).2 ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩).ne'
  refine ⟨-Real.exp (-0.6), subset_tsupport _ ?_, -Real.exp 0.6, subset_tsupport _ ?_,
    Real.exp (-0.6), subset_tsupport _ ?_, Real.exp 0.6, subset_tsupport _ ?_, ?_⟩
  · rw [Function.mem_support, wide0]
    simpa only [neg_neg] using hm (c := 0.32) (u := -0.6) (by norm_num) (by norm_num)
  · rw [Function.mem_support, wide1]
    simpa only [neg_neg] using hm (c := -0.32) (u := 0.6) (by norm_num) (by norm_num)
  · rw [Function.mem_support, wide2]
    exact hm (by norm_num) (by norm_num)
  · rw [Function.mem_support, wide3]
    exact hm (by norm_num) (by norm_num)
  have h0 := Real.exp_pos (-0.6)
  have h1 : Real.exp (-0.6) < Real.exp 0.6 := Real.exp_lt_exp.2 (by norm_num)
  have e : crossRatio (-Real.exp (-0.6)) (-Real.exp 0.6) (Real.exp (-0.6)) (Real.exp 0.6)
      = Real.cosh 0.6 ^ 2 := by
    have e1 : Real.exp (-0.6) = (Real.exp 0.6)⁻¹ := Real.exp_neg _
    have h2 := (Real.exp_pos 0.6).ne'
    rw [crossRatio, Real.cosh_eq, e1]
    field_simp
    ring
  have b1 := le_cosh_sq 0.6
  have b2 := cosh_sq_le (x := 0.6) (by norm_num) (by norm_num)
  norm_num at b1 b2
  refine pointKernel_neg (by linarith) (by linarith) h1 ?_ ?_ <;> rw [e] <;> norm_num <;> linarith

/-- The criterion of `overlap_pos_of_close` does not apply to these teeth. -/
theorem wideTeeth_not_close : ¬ Close 1.2378 wideTeeth := by
  intro h
  obtain ⟨a, ha, b, hb, s, hs, t, ht, hk⟩ := wideTeeth_kernel_neg
  obtain ⟨hba, has, hst, hX⟩ := h b hb a ha s hs t ht
  refine lt_asymm hk (pointKernel_pos hba has hst ?_)
  rwa [crossRatio, div_le_iff₀ (mul_pos (by linarith) (by linarith))]

end CleanHRT.TwoTeeth

-- `#print axioms` for the seven theorems on `wideTeeth`: [propext, Classical.choice, Quot.sound]
