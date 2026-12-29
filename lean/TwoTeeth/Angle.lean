import TwoTeeth.Interface

/-!
# The angular integral in closed form

`angleInt h l = π * angleVal x y` with `x = exp (-|l + h|)` and `y = exp (-|l - h|)`.

Since `cosh u + cos θ = (1 + 2 x cos θ + x²) / (2 x)` for `x = exp (-|u|)`, the denominators are
those of the Poisson kernel.

1. `∫ cos (n θ) / (1 + 2 x cos θ + x²) = (-x)ⁿ π / (1 - x²)` over `[0, π]`: an explicit
   antiderivative for `n = 0`, then a recurrence in `n`.
2. `sin⁶ θ cos 4θ` is a cosine polynomial, so its integral against `1 / (1 + 2 x cos θ + x²)` is a
   polynomial in `x` times `π`. The square of that denominator reduces to the same case by parts.
3. Partial fractions for the two factors, which differ because `h ≠ 0` and `l ≠ 0`.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT
namespace Angle

/-- `|1 + x exp (i θ)|² > 0`. -/
lemma den_pos {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (θ : ℝ) :
    0 < 1 + 2 * x * Real.cos θ + x ^ 2 := by
  have h := mul_nonneg x0.le (by linarith [Real.neg_one_le_cos θ] : (0 : ℝ) ≤ 1 + Real.cos θ)
  nlinarith [sq_pos_of_pos (sub_pos.2 x1)]

/-- Continuous functions over that denominator are continuous. -/
lemma cont {x : ℝ} (x0 : 0 < x) (x1 : x < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun θ => f θ / (1 + 2 * x * Real.cos θ + x ^ 2) :=
  hf.div (by fun_prop) fun θ => (den_pos x0 x1 θ).ne'

/-- The case `n = 0`, from the antiderivative `(θ - 2 arg (1 + x exp (i θ))) / (1 - x²)`. -/
lemma int_one {x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, 1 / (1 + 2 * x * Real.cos θ + x ^ 2) = Real.pi / (1 - x ^ 2) := by
  have hx : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hD : ∀ θ, HasDerivAt
      (fun θ => (θ - 2 * Real.arctan (x * Real.sin θ / (1 + x * Real.cos θ))) / (1 - x ^ 2))
      (1 / (1 + 2 * x * Real.cos θ + x ^ 2)) θ := by
    intro θ
    have hc : 0 < 1 + x * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
    have e1 : HasDerivAt (fun θ => x * Real.sin θ) (x * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul x
    have e2 : HasDerivAt (fun θ => 1 + x * Real.cos θ) (x * -Real.sin θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul x).const_add 1
    refine (((hasDerivAt_id' θ).fun_sub
      ((e1.fun_div e2 hc.ne').arctan.const_mul 2)).div_const (1 - x ^ 2)).congr_deriv ?_
    have hd := den_pos x0 x1 θ
    have hs := Real.sin_sq_add_cos_sq θ
    have k : 1 / (1 + (x * Real.sin θ / (1 + x * Real.cos θ)) ^ 2)
        = (1 + x * Real.cos θ) ^ 2 / (1 + 2 * x * Real.cos θ + x ^ 2) := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hc.ne'), one_div_div]
      congr 1
      linear_combination x ^ 2 * hs
    rw [k, div_mul_div_comm, mul_comm ((1 + x * Real.cos θ) ^ 2),
      mul_div_mul_right _ _ (pow_ne_zero 2 hc.ne')]
    field_simp
    linear_combination (-2 * x ^ 2) * hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ)
    ((cont x0 x1 continuous_const).intervalIntegrable _ _)]
  simp

/-- `∫ cos (n θ) = 0` over `[0, π]` for `n ≥ 1`. -/
lemma int_cos_nat (n : ℕ) : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((n + 1 : ℕ) : ℝ) * θ) = 0 := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hn, integral_cos,
    Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, sub_zero, smul_zero]

/-- `cos ((n + 2) θ) = 2 cos θ cos ((n + 1) θ) - cos (n θ)`. -/
lemma cos_rec (n : ℕ) (θ : ℝ) : Real.cos (((n + 2 : ℕ) : ℝ) * θ)
    = 2 * Real.cos θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) - Real.cos ((n : ℝ) * θ) := by
  rw [Real.two_mul_cos_mul_cos, show θ - ((n + 1 : ℕ) : ℝ) * θ = -((n : ℝ) * θ) by push_cast; ring,
    Real.cos_neg, show θ + ((n + 1 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ by push_cast; ring]
  ring

/-- The Fourier coefficients of the Poisson kernel. -/
lemma int_cos {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) / (1 + 2 * x * Real.cos θ + x ^ 2)
      = (-x) ^ n * (Real.pi / (1 - x ^ 2)) := by
  have hx : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hi : ∀ m : ℕ, IntervalIntegrable
      (fun θ => Real.cos ((m : ℝ) * θ) / (1 + 2 * x * Real.cos θ + x ^ 2)) volume 0 Real.pi :=
    fun m => (cont x0 x1 (by fun_prop)).intervalIntegrable _ _
  induction n using Nat.twoStepInduction with
  | zero => simpa using int_one x0 x1
  | one =>
    have e : ∀ θ : ℝ, Real.cos (((1 : ℕ) : ℝ) * θ) / (1 + 2 * x * Real.cos θ + x ^ 2)
        = 1 / (2 * x) - (1 + x ^ 2) / (2 * x) * (1 / (1 + 2 * x * Real.cos θ + x ^ 2)) := by
      intro θ
      obtain ⟨D, hD⟩ : ∃ D, D = 1 + 2 * x * Real.cos θ + x ^ 2 := ⟨_, rfl⟩
      have hD0 : D ≠ 0 := hD ▸ (den_pos x0 x1 θ).ne'
      rw [Nat.cast_one, one_mul, ← hD]
      field_simp
      linear_combination -hD
    have hi1 : IntervalIntegrable
        (fun θ => (1 + x ^ 2) / (2 * x) * (1 / (1 + 2 * x * Real.cos θ + x ^ 2)))
        volume 0 Real.pi :=
      ((cont x0 x1 continuous_const).const_mul _).intervalIntegrable _ _
    simp_rw [e]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi1,
      intervalIntegral.integral_const_mul, int_one x0 x1, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    ring
  | more n h0 h1 =>
    have e : ∀ θ : ℝ, Real.cos (((n + 2 : ℕ) : ℝ) * θ) / (1 + 2 * x * Real.cos θ + x ^ 2)
        = 1 / x * Real.cos (((n + 1 : ℕ) : ℝ) * θ)
          - (1 + x ^ 2) / x * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) / (1 + 2 * x * Real.cos θ + x ^ 2))
          - Real.cos ((n : ℝ) * θ) / (1 + 2 * x * Real.cos θ + x ^ 2) := by
      intro θ
      obtain ⟨D, hD⟩ : ∃ D, D = 1 + 2 * x * Real.cos θ + x ^ 2 := ⟨_, rfl⟩
      have hD0 : D ≠ 0 := hD ▸ (den_pos x0 x1 θ).ne'
      rw [cos_rec, ← hD]
      field_simp
      linear_combination -Real.cos (((n + 1 : ℕ) : ℝ) * θ) * hD
    have hi0 : IntervalIntegrable (fun θ : ℝ => 1 / x * Real.cos (((n + 1 : ℕ) : ℝ) * θ))
        volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [e]
    rw [intervalIntegral.integral_sub (hi0.sub ((hi (n + 1)).const_mul _)) (hi n),
      intervalIntegral.integral_sub hi0 ((hi (n + 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, h1,
      int_cos_nat]
    field_simp
    ring

/-- Cosine polynomials against the Poisson kernel. -/
lemma int_sum {x : ℝ} (x0 : 0 < x) (x1 : x < 1) {N : ℕ} (a : Fin N → ℝ) (m : Fin N → ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (∑ i, a i * Real.cos ((m i : ℝ) * θ)) / (1 + 2 * x * Real.cos θ + x ^ 2)
      = (∑ i, a i * (-x) ^ m i) * (Real.pi / (1 - x ^ 2)) := by
  simp_rw [Finset.sum_div, mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    ((cont x0 x1 (by fun_prop)).const_mul _).intervalIntegrable _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_const_mul, int_cos x0 x1, mul_assoc]

/-- `cos (k θ)` for `k = 2, …, 10` as polynomials in `c = cos θ`. -/
lemma cos_vals (θ c : ℝ) (hc : Real.cos θ = c) :
    Real.cos (2 * θ) = 2 * c ^ 2 - 1 ∧ Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c ∧
    Real.cos (4 * θ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 ∧
    Real.cos (5 * θ) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c ∧
    Real.cos (6 * θ) = 32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1 ∧
    Real.cos (7 * θ) = 64 * c ^ 7 - 112 * c ^ 5 + 56 * c ^ 3 - 7 * c ∧
    Real.cos (8 * θ) = 128 * c ^ 8 - 256 * c ^ 6 + 160 * c ^ 4 - 32 * c ^ 2 + 1 ∧
    Real.cos (9 * θ) = 256 * c ^ 9 - 576 * c ^ 7 + 432 * c ^ 5 - 120 * c ^ 3 + 9 * c ∧
    Real.cos (10 * θ)
      = 512 * c ^ 10 - 1280 * c ^ 8 + 1120 * c ^ 6 - 400 * c ^ 4 + 50 * c ^ 2 - 1 := by
  have r := fun n => cos_rec n θ
  have c2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := by rw [Real.cos_two_mul, hc]
  have c3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by rw [Real.cos_three_mul, hc]
  have c4 := r 2
  have c5 := r 3
  have c6 := r 4
  have c7 := r 5
  have c8 := r 6
  have c9 := r 7
  have c10 := r 8
  norm_num [hc] at c4 c5 c6 c7 c8 c9 c10
  rw [c2, c3] at c4
  rw [c3, c4] at c5
  rw [c4, c5] at c6
  rw [c5, c6] at c7
  rw [c6, c7] at c8
  rw [c7, c8] at c9
  rw [c8, c9] at c10
  refine ⟨c2, c3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c4]; ring
  · rw [c5]; ring
  · rw [c6]; ring
  · rw [c7]; ring
  · rw [c8]; ring
  · rw [c9]; ring
  · rw [c10]; ring

/-- `sin⁶ θ cos 4θ` as a cosine polynomial. -/
lemma num_eq (θ : ℝ) : Real.sin θ ^ 6 * Real.cos (4 * θ)
    = ∑ i, (![6 / 64, -16 / 64, 20 / 64, -15 / 64, 6 / 64, -1 / 64] : Fin 6 → ℝ) i
        * Real.cos (((![0, 2, 4, 6, 8, 10] : Fin 6 → ℕ) i : ℝ) * θ) := by
  obtain ⟨c2, -, c4, -, c6, -, c8, -, c10⟩ := cos_vals θ _ rfl
  have s : Real.sin θ ^ 6 = (1 - Real.cos θ ^ 2) ^ 3 := by rw [← Real.sin_sq]; ring
  simp [Fin.sum_univ_succ, c2, c4, c6, c8, c10, s]
  ring

/-- The derivative of `sin⁵ θ cos 4θ` as a cosine polynomial. -/
lemma der_eq (θ : ℝ) :
    5 * Real.sin θ ^ 4 * Real.cos θ * Real.cos (4 * θ) - 4 * Real.sin θ ^ 5 * Real.sin (4 * θ)
    = ∑ i, (![6 / 32, -30 / 32, 50 / 32, -35 / 32, 9 / 32] : Fin 5 → ℝ) i
        * Real.cos (((![1, 3, 5, 7, 9] : Fin 5 → ℕ) i : ℝ) * θ) := by
  obtain ⟨c2, c3, c4, c5, -, c7, -, c9, -⟩ := cos_vals θ _ rfl
  have s4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by rw [← Real.sin_sq]; ring
  have s6 : Real.sin θ ^ 5 * Real.sin (4 * θ)
      = 4 * (1 - Real.cos θ ^ 2) ^ 3 * Real.cos θ * (2 * Real.cos θ ^ 2 - 1) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul, c2, ← Real.sin_sq]
    ring
  rw [mul_assoc 4, s6, s4]
  simp [Fin.sum_univ_succ, c3, c4, c5, c7, c9]
  ring

/-- One factor in the denominator. -/
lemma int_num {x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 6 * Real.cos (4 * θ) / (1 + 2 * x * Real.cos θ + x ^ 2)
      = Real.pi * ((6 - 10 * x ^ 2 + 10 * x ^ 4 - 5 * x ^ 6 + x ^ 8) / 64) := by
  have hx : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp_rw [num_eq]
  rw [int_sum x0 x1]
  simp [Fin.sum_univ_succ]
  field_simp
  ring

/-- Two equal factors in the denominator: by parts, since
`(1 / D)' = 2 x sin θ / D ^ 2` for `D = 1 + 2 x cos θ + x²`. -/
lemma int_num_sq {x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ 6 * Real.cos (4 * θ) / (1 + 2 * x * Real.cos θ + x ^ 2) ^ 2
      = Real.pi * ((6 - 24 * x ^ 2 + 26 * x ^ 4 - 9 * x ^ 6) / 64) := by
  have hx : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hD : ∀ θ, HasDerivAt
      (fun θ => Real.sin θ ^ 5 * Real.cos (4 * θ) / (1 + 2 * x * Real.cos θ + x ^ 2))
      ((5 * Real.sin θ ^ 4 * Real.cos θ * Real.cos (4 * θ) - 4 * Real.sin θ ^ 5 * Real.sin (4 * θ))
          / (1 + 2 * x * Real.cos θ + x ^ 2)
        + 2 * x * (Real.sin θ ^ 6 * Real.cos (4 * θ)
            / (1 + 2 * x * Real.cos θ + x ^ 2) ^ 2)) θ := by
    intro θ
    have e1 : HasDerivAt (fun θ => Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow 5
    have e2 : HasDerivAt (fun θ => Real.cos (4 * θ)) (-Real.sin (4 * θ) * 4) θ := by
      simpa using ((hasDerivAt_id' θ).const_mul 4).cos
    have e3 : HasDerivAt (fun θ => 1 + 2 * x * Real.cos θ + x ^ 2) (2 * x * -Real.sin θ) θ :=
      (((Real.hasDerivAt_cos θ).const_mul (2 * x)).const_add 1).add_const _
    refine ((e1.fun_mul e2).fun_div e3 (den_pos x0 x1 θ).ne').congr_deriv ?_
    obtain ⟨D, hD⟩ : ∃ D, D = 1 + 2 * x * Real.cos θ + x ^ 2 := ⟨_, rfl⟩
    have hD0 : D ≠ 0 := hD ▸ (den_pos x0 x1 θ).ne'
    rw [← hD]
    field_simp
    ring
  have i1 : IntervalIntegrable (fun θ => (5 * Real.sin θ ^ 4 * Real.cos θ * Real.cos (4 * θ)
      - 4 * Real.sin θ ^ 5 * Real.sin (4 * θ)) / (1 + 2 * x * Real.cos θ + x ^ 2))
      volume 0 Real.pi := (cont x0 x1 (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => 2 * x * (Real.sin θ ^ 6 * Real.cos (4 * θ)
      / (1 + 2 * x * Real.cos θ + x ^ 2) ^ 2)) volume 0 Real.pi :=
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop)
      fun θ => (pow_pos (den_pos x0 x1 θ) 2).ne')).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at h
  simp_rw [der_eq] at h
  rw [int_sum x0 x1] at h
  simp [Fin.sum_univ_succ] at h
  have h' := eq_neg_of_add_eq_zero_right h
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero x0.ne')
  rw [h']
  field_simp
  ring

/-- `cosh u + c` in terms of `x = exp (-|u|)`. -/
lemma cosh_add (u c : ℝ) : Real.cosh u + c
    = (1 + 2 * Real.exp (-|u|) * c + Real.exp (-|u|) ^ 2) / (2 * Real.exp (-|u|)) := by
  have h : Real.exp |u| = (Real.exp (-|u|))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h0 := (Real.exp_pos (-|u|)).ne'
  rw [← Real.cosh_abs, Real.cosh_eq, h]
  field_simp
  ring

/-- Partial fractions. With `P = 1 + 2 x c + x²`, `Q = 1 + 2 y c + y²` one has
`x Q - y P = (x - y) (1 - x y)`, so the product of the two factors splits. -/
lemma split_eq {x y P Q E : ℝ} (N : ℝ) (x0 : x ≠ 0) (y0 : y ≠ 0) (P0 : P ≠ 0) (Q0 : Q ≠ 0)
    (E0 : E ≠ 0) (hE : x * Q - y * P = E) :
    N / ((P / (2 * x)) ^ 2 * (Q / (2 * y)) ^ 2)
      = (16 * x ^ 4 * y ^ 2 / E ^ 2 * (N / P ^ 2) + 16 * x ^ 2 * y ^ 4 / E ^ 2 * (N / Q ^ 2))
        - (32 * x ^ 4 * y ^ 3 / E ^ 3 * (N / P) - 32 * x ^ 3 * y ^ 4 / E ^ 3 * (N / Q)) := by
  field_simp
  linear_combination (-16 * N * (E * (E + (x * Q - y * P)) - 2 * x * y * P * Q)) * hE

/-- The angular integral for `0 < x, y < 1`, `x ≠ y`. -/
lemma int_pair {x y : ℝ} (x0 : 0 < x) (x1 : x < 1) (y0 : 0 < y) (y1 : y < 1) (ne : x ≠ y) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 6 * Real.cos (4 * θ)
        / (((1 + 2 * x * Real.cos θ + x ^ 2) / (2 * x)) ^ 2
          * ((1 + 2 * y * Real.cos θ + y ^ 2) / (2 * y)) ^ 2)
      = Real.pi * angleVal x y := by
  have hxy : 1 - x * y ≠ 0 := by nlinarith
  have hd : x - y ≠ 0 := sub_ne_zero.2 ne
  have cN : Continuous fun θ => Real.sin θ ^ 6 * Real.cos (4 * θ) := by fun_prop
  have i1 : ∀ {z : ℝ}, 0 < z → z < 1 → ∀ C : ℝ, IntervalIntegrable (fun θ => C *
      (Real.sin θ ^ 6 * Real.cos (4 * θ) / (1 + 2 * z * Real.cos θ + z ^ 2))) volume 0 Real.pi :=
    fun z0 z1 C => ((cont z0 z1 cN).const_mul C).intervalIntegrable _ _
  have i2 : ∀ {z : ℝ}, 0 < z → z < 1 → ∀ C : ℝ, IntervalIntegrable (fun θ => C *
      (Real.sin θ ^ 6 * Real.cos (4 * θ) / (1 + 2 * z * Real.cos θ + z ^ 2) ^ 2))
      volume 0 Real.pi :=
    fun z0 z1 C => (continuous_const.mul (cN.div (by fun_prop)
      fun θ => (pow_pos (den_pos z0 z1 θ) 2).ne')).intervalIntegrable _ _
  simp_rw [fun θ => split_eq (Real.sin θ ^ 6 * Real.cos (4 * θ)) x0.ne' y0.ne'
    (den_pos x0 x1 θ).ne' (den_pos y0 y1 θ).ne' (mul_ne_zero hd hxy)
    (show _ = (x - y) * (1 - x * y) by ring)]
  rw [intervalIntegral.integral_sub ((i2 x0 x1 _).add (i2 y0 y1 _))
      ((i1 x0 x1 _).sub (i1 y0 y1 _)),
    intervalIntegral.integral_add (i2 x0 x1 _) (i2 y0 y1 _),
    intervalIntegral.integral_sub (i1 x0 x1 _) (i1 y0 y1 _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [int_num x0 x1, int_num y0 y1, int_num_sq x0 x1, int_num_sq y0 y1, angleVal]
  field_simp
  ring

end Angle

/-- **The angular integral in closed form.** -/
theorem angleInt_eq {h l : ℝ} (hh : 0 < h) (hl : l ≠ 0) (h1 : l + h ≠ 0) (h2 : l - h ≠ 0) :
    angleInt h l = Real.pi * angleVal (Real.exp (-|l + h|)) (Real.exp (-|l - h|)) := by
  have x1 : Real.exp (-|l + h|) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (abs_pos.2 h1))
  have y1 : Real.exp (-|l - h|) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (abs_pos.2 h2))
  have ne : Real.exp (-|l + h|) ≠ Real.exp (-|l - h|) := fun e => by
    rcases abs_eq_abs.1 (neg_injective (Real.exp_injective e)) with e | e
    · linarith
    · exact hl (by linarith)
  unfold angleInt stripFun
  simp_rw [Angle.cosh_add]
  exact Angle.int_pair (Real.exp_pos _) x1 (Real.exp_pos _) y1 ne

end CleanHRT.TwoTeeth

-- #print axioms CleanHRT.TwoTeeth.angleInt_eq
-- 'CleanHRT.TwoTeeth.angleInt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

