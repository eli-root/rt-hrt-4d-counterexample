import CleanHRT.Domination
import TwoTeeth.Interface

/-!
# The integral (12) as an average over one point in each tooth

`shearOverlap g = 72/π⁴ ∫ g₁(a) g₂(b) g₃(s) g₄(t) pointKernel a b s t da db ds dt`, for any
admissible teeth. In particular `shearOverlap g > 0` if `pointKernel > 0` on the four supports.

1. With `x = y - z r` the extensions and the two shear components become integrals of the profile
   against explicit kernels of the horizontal distance `y - x`; their product is `kern`.
2. `|kern|` is at most `(π/2)⁴ z⁻⁶` times the product of the four kernels of `ext`, so the integrand
   is dominated by `Φ₁ Φ₂ Φ₃ Φ₄ / z⁶` after integration over the tooth points. This is integrable
   over the bulk half-plane: at each point all but one of the teeth are far away, and a far tooth
   has `Φ ≤ K z³`.
3. Fubini's theorem swaps the bulk integral and the four tooth integrals.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

namespace Fubini

/-! ### The kernels as functions of the horizontal distance -/

/-- `(2/π) z³ / (d² + z²)²`: the kernel of `ext`, `d` the horizontal distance. -/
def pk (z d : ℝ) : ℝ := 2 / Real.pi * z ^ 3 / (d ^ 2 + z ^ 2) ^ 2

/-- The kernel of the diagonal shear component `xx`. -/
def kxx (z d : ℝ) : ℝ :=
  -(3 / Real.pi) * z * (z ^ 4 - 6 * z ^ 2 * d ^ 2 + d ^ 4) / (d ^ 2 + z ^ 2) ^ 4

/-- The kernel of the off-diagonal shear component `xy`. -/
def kxy (z d : ℝ) : ℝ :=
  -(12 / Real.pi) * z ^ 2 * d * (d ^ 2 - z ^ 2) / (d ^ 2 + z ^ 2) ^ 4

/-- The substitution `x = y - z r`. -/
lemma E_subst (k a : ℝ → ℝ) {s : Plane} (hs : s ∈ upper) :
    E k a s = ∫ x, s.2⁻¹ * k ((s.1 - x) / s.2) * a x := by
  have hz : 0 < s.2 := hs
  have e : ∀ r, k r * a (s.1 - s.2 * r)
      = (fun u => k (u / s.2) * a (s.1 - u)) (s.2 * r) := fun r => by
    simp only [mul_div_cancel_left₀ _ hz.ne']
  unfold E
  simp only [e]
  rw [Measure.integral_comp_mul_left (fun u => k (u / s.2) * a (s.1 - u)),
    ← integral_sub_left_eq_self (fun u => k (u / s.2) * a (s.1 - u)) volume s.1,
    abs_of_pos (inv_pos.2 hz), smul_eq_mul, ← integral_const_mul]
  simp only [sub_sub_cancel, mul_assoc]

lemma ext_kernel (a : ℝ → ℝ) {s : Plane} (hs : s ∈ upper) :
    ext a s = ∫ x, pk s.2 (s.1 - x) * a x := by
  have hz : 0 < s.2 := hs
  rw [ext_eq, E_subst P a hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := Real.pi_pos
  simp only [P, pk]
  congr 1
  field_simp
  ring

lemma xx_kernel {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {s : Plane}
    (hs : s ∈ upper) : xx a s = ∫ x, kxx s.2 (s.1 - x) * a x := by
  have hz : 0 < s.2 := hs
  rw [(shear_kernels ha hc s hs).1, E_subst Kx a hs, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := Real.pi_pos
  simp only [Kx, kxx]
  rw [mul_div_right_comm]
  congr 1
  field_simp
  ring

lemma xy_kernel {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {s : Plane}
    (hs : s ∈ upper) : xy a s = ∫ x, kxy s.2 (s.1 - x) * a x := by
  have hz : 0 < s.2 := hs
  rw [(shear_kernels ha hc s hs).2, E_subst Ky a hs, ← integral_neg, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have := Real.pi_pos
  simp only [Ky, kxy]
  rw [← neg_mul, mul_div_right_comm]
  congr 1
  field_simp
  ring

/-- The product of the four kernels is the integrand of (12) for point teeth. -/
lemma kernel_prod {a b s t : ℝ} {p : Plane} (hp : p ∈ upper) :
    pk p.2 (p.1 - a) * pk p.2 (p.1 - b) *
      (2 * (kxx p.2 (p.1 - s) * kxx p.2 (p.1 - t) + kxy p.2 (p.1 - s) * kxy p.2 (p.1 - t)))
        / p.2 ^ 2 = 72 / Real.pi ^ 4 * kern a b s t p := by
  have hz : 0 < p.2 := hp
  have := Real.pi_pos
  unfold pk kxx kxy kern shearNum
  generalize p.1 - a = da
  generalize p.1 - b = db
  generalize p.1 - s = ds
  generalize p.1 - t = dt
  generalize p.2 = z at *
  field_simp
  ring

/-! ### Bounds -/

lemma pk_nonneg {z : ℝ} (hz : 0 < z) (d : ℝ) : 0 ≤ pk z d := by
  have := Real.pi_pos
  unfold pk; positivity

/-- `|Re (w₁ conj w₂)| ≤ |w₁| |w₂|` for `w₁ = (p - s)⁴`, `w₂ = (p - t)⁴`. -/
lemma abs_shearNum_le (s t : ℝ) (p : Plane) :
    |shearNum s t p| ≤ ((p.1 - s) ^ 2 + p.2 ^ 2) ^ 2 * ((p.1 - t) ^ 2 + p.2 ^ 2) ^ 2 := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  unfold shearNum
  generalize p.1 - s = u
  generalize p.1 - t = v
  generalize p.2 = z
  -- `|w₁ w₂|² = Re (w₁ conj w₂)² + Im (w₁ conj w₂)²`
  have e : (((u ^ 2 + z ^ 2) ^ 2 * (v ^ 2 + z ^ 2) ^ 2) ^ 2 : ℝ)
      = ((z ^ 4 - 6 * z ^ 2 * u ^ 2 + u ^ 4) * (z ^ 4 - 6 * z ^ 2 * v ^ 2 + v ^ 4)
        + 16 * z ^ 2 * u * v * (u ^ 2 - z ^ 2) * (v ^ 2 - z ^ 2)) ^ 2
      + ((z ^ 4 - 6 * z ^ 2 * u ^ 2 + u ^ 4) * (4 * z * v * (v ^ 2 - z ^ 2))
        - (4 * z * u * (u ^ 2 - z ^ 2)) * (z ^ 4 - 6 * z ^ 2 * v ^ 2 + v ^ 4)) ^ 2 := by ring
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The integrand for point teeth is at most `(π/2)⁴ z⁻⁶` times the product of the four kernels of
`ext`. -/
lemma abs_kern_le (a b s t : ℝ) {p : Plane} (hp : p ∈ upper) :
    |kern a b s t p| ≤ (Real.pi / 2) ^ 4 * (p.2 ^ 6)⁻¹ *
      (pk p.2 (p.1 - a) * (pk p.2 (p.1 - b) * (pk p.2 (p.1 - s) * pk p.2 (p.1 - t)))) := by
  have hz : 0 < p.2 := hp
  have hπ := Real.pi_pos
  have h := abs_shearNum_le s t p
  unfold kern pk
  rw [abs_div, abs_mul, abs_of_pos (show 0 < p.2 ^ 6 by positivity),
    abs_of_pos (show 0 < ((p.1 - a) ^ 2 + p.2 ^ 2) ^ 2 * ((p.1 - b) ^ 2 + p.2 ^ 2) ^ 2
      * ((p.1 - s) ^ 2 + p.2 ^ 2) ^ 4 * ((p.1 - t) ^ 2 + p.2 ^ 2) ^ 4 by positivity)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans_eq ?_
  have h1 : (p.1 - a) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have h2 : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have h3 : (p.1 - s) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have h4 : (p.1 - t) ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  generalize (p.1 - a) ^ 2 + p.2 ^ 2 = da at *
  generalize (p.1 - b) ^ 2 + p.2 ^ 2 = db at *
  generalize (p.1 - s) ^ 2 + p.2 ^ 2 = ds at *
  generalize (p.1 - t) ^ 2 + p.2 ^ 2 = dt at *
  field_simp

variable {g : Fin 4 → ℝ → ℝ}

/-- One distance `δ` separates all four supports. -/
lemma common_gap (hg : Teeth g) : ∃ δ > 0, Pairwise fun i j =>
    Disjoint (Metric.thickening δ (tsupport (g i))) (Metric.thickening δ (tsupport (g j))) := by
  have h : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), i ≠ j →
      Disjoint (Metric.thickening δ (tsupport (g i))) (Metric.thickening δ (tsupport (g j))) := by
    intro i j
    by_cases hij : i = j
    · exact .of_forall fun δ h => absurd hij h
    obtain ⟨δ₀, h0, hd⟩ := (hg.separated hij).exists_thickenings (hg.compact i)
      (isClosed_tsupport _)
    filter_upwards [Ioo_mem_nhdsGT h0] with δ hδ _
    exact hd.mono (Metric.thickening_mono hδ.2.le _) (Metric.thickening_mono hδ.2.le _)
  obtain ⟨δ, hδ, h0⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j => h i j).and
    self_mem_nhdsWithin).exists
  exact ⟨δ, h0, fun i j hij => hδ i j hij⟩

/-- Two factors that are at most `K z³` and at most 1 beat `z⁻⁶`. -/
lemma two_far {a b c d z K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ub : b ≤ 1) (uc : c ≤ 1) (ud : d ≤ 1) (hz : 0 < z) (hK : 1 ≤ K)
    (fb : b ≤ K * z ^ 3) (fc : c ≤ K * z ^ 3) :
    a * b * c * d / z ^ 6 ≤ 2 * K ^ 2 * (a * (1 + z ^ 2)⁻¹) := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h1 : a * b * c * d ≤ a * (b * c) := by
    rw [mul_assoc a b c]
    exact mul_le_of_le_one_right (by positivity) ud
  have h2 : b * c / z ^ 6 ≤ 2 * K ^ 2 * (1 + z ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total z 1 with hz1 | hz1
    · have t : 1 + z ^ 2 ≤ 2 := by nlinarith
      calc b * c * (1 + z ^ 2) ≤ (K * z ^ 3) * (K * z ^ 3) * 2 :=
            mul_le_mul (mul_le_mul fb fc hc (by positivity)) t (by positivity) (by positivity)
        _ = _ := by ring
    · have t : 1 + z ^ 2 ≤ 2 * z ^ 6 := by
        have u : z ^ 2 ≤ z ^ 6 := pow_le_pow_right₀ hz1 (by decide)
        have v : 1 ≤ z ^ 6 := one_le_pow₀ hz1
        linarith
      calc b * c * (1 + z ^ 2) ≤ 1 * (2 * z ^ 6) :=
            mul_le_mul ((mul_le_mul ub uc hc zero_le_one).trans_eq (one_mul 1)) t (by positivity)
              zero_le_one
        _ ≤ K ^ 2 * (2 * z ^ 6) := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = _ := by ring
  calc a * b * c * d / z ^ 6 ≤ a * (b * c) / z ^ 6 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = a * (b * c / z ^ 6) := by ring
    _ ≤ a * (2 * K ^ 2 * (1 + z ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 ha
    _ = _ := by ring

/-- `Φ₁ Φ₂ Φ₃ Φ₄ / z⁶` is integrable: at each point at least three of the four teeth are far
away. -/
theorem four_ext_integrable (hg : Teeth g) :
    IntegrableOn (fun p : Plane => ext (g 0) p * ext (g 1) p * ext (g 2) p * ext (g 3) p / p.2 ^ 6)
      upper := by
  obtain ⟨δ, hδ, hd⟩ := common_gap hg
  choose C hC hfar using fun i => hg.far_bound hδ i
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, C i ≤ K := (Finite.bddAbove_range C).imp fun K h i => h ⟨i, rfl⟩
  have hK1 : 1 ≤ K := (hC 0).trans (hK 0)
  have L (i) := ext_weight_integrable (hg.smooth i) (hg.compact i) (hg.nonneg i)
  have hs : Integrable fun p : Plane => ∑ i, 2 * K ^ 2 * (ext (g i) p * (1 + p.2 ^ 2)⁻¹) :=
    integrable_finsetSum _ fun i _ => (L i).const_mul _
  refine hs.integrableOn.mono' ?_ ?_
  · have c (i) := (ext_contDiff (hg.smooth i) (hg.compact i)).continuous
    exact ((((c 0).mul (c 1)).mul (c 2)).mul (c 3)).measurable.div
      (measurable_snd.pow_const 6) |>.aestronglyMeasurable
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with p hp
  have hz : 0 < p.2 := hp
  have n (i) := ext_nonneg (hg.nonneg i) p
  have u (i) := hg.ext_le i p
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  have n3 := n 3
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- one tooth may be close, the others are far
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, ext (g j) p ≤ K * p.2 ^ 3 := by
    have far (j) (h : p.1 ∉ Metric.thickening δ (tsupport (g j))) : ext (g j) p ≤ K * p.2 ^ 3 :=
      (hfar j p hp h).trans (mul_le_mul_of_nonneg_right (hK j) (by positivity))
    by_cases h : ∃ i, p.1 ∈ Metric.thickening δ (tsupport (g i))
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj => far j fun h => disjoint_left.1 (hd hj) h hi⟩
    · exact ⟨0, fun j _ => far j (not_exists.1 h j)⟩
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => 2 * K ^ 2 * (ext (g i) p * (1 + p.2 ^ 2)⁻¹))
    (fun i _ => mul_nonneg (by positivity) (mul_nonneg (n i) (by positivity))) (Finset.mem_univ i))
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  · exact two_far (n 0) (n 1) (n 2) (u 1) (u 2) (u 3) hz hK1
      (hi 1 (by decide)) (hi 2 (by decide))
  · refine (le_of_eq ?_).trans (two_far (n 1) (n 0) (n 2) (u 0) (u 2) (u 3) hz hK1
      (hi 0 (by decide)) (hi 2 (by decide)))
    ring
  · refine (le_of_eq ?_).trans (two_far (n 2) (n 0) (n 1) (u 0) (u 1) (u 3) hz hK1
      (hi 0 (by decide)) (hi 1 (by decide)))
    ring
  · refine (le_of_eq ?_).trans (two_far (n 3) (n 0) (n 1) (u 0) (u 1) (u 2) hz hK1
      (hi 0 (by decide)) (hi 1 (by decide)))
    ring

/-! ### Products over the four tooth points -/

/-- One point in each of the four teeth. -/
abbrev Quad := ℝ × ℝ × ℝ × ℝ

lemma quad_integrable {A B C D : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B)
    (hC : Integrable C) (hD : Integrable D) :
    Integrable fun q : Quad => A q.1 * (B q.2.1 * (C q.2.2.1 * D q.2.2.2)) :=
  hA.mul_prod (hB.mul_prod (hC.mul_prod hD))

lemma quad_integral (A B C D : ℝ → ℝ) :
    ∫ q : Quad, A q.1 * (B q.2.1 * (C q.2.2.1 * D q.2.2.2))
      = (∫ x, A x) * ((∫ x, B x) * ((∫ x, C x) * ∫ x, D x)) := by
  rw [← integral_prod_mul C D, ← integral_prod_mul B, ← integral_prod_mul A]
  rfl

lemma cont_pk {p : Plane} (hp : p ∈ upper) : Continuous fun x => pk p.2 (p.1 - x) := by
  have hz : 0 < p.2 := hp
  unfold pk; fun_prop (disch := intro x; positivity)

lemma cont_kxx {p : Plane} (hp : p ∈ upper) : Continuous fun x => kxx p.2 (p.1 - x) := by
  have hz : 0 < p.2 := hp
  unfold kxx; fun_prop (disch := intro x; positivity)

lemma cont_kxy {p : Plane} (hp : p ∈ upper) : Continuous fun x => kxy p.2 (p.1 - x) := by
  have hz : 0 < p.2 := hp
  unfold kxy; fun_prop (disch := intro x; positivity)

lemma kernel_mul_integrable {k a : ℝ → ℝ} (hk : Continuous k) (ha : Continuous a)
    (hc : HasCompactSupport a) : Integrable fun x => k x * a x :=
  (hk.mul ha).integrable_of_hasCompactSupport (hc.mul_left (f := k))

/-- The integrand of (12) at the bulk point `p` and the four tooth points `q`, without `72 / π⁴`. -/
def quadFun (g : Fin 4 → ℝ → ℝ) (p : Plane) (q : Quad) : ℝ :=
  g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 * kern q.1 q.2.1 q.2.2.1 q.2.2.2 p

/-- At a fixed bulk point, the integrand of (12) is the integral over the four tooth points. -/
lemma overlap_pointwise (hg : Teeth g) {p : Plane} (hp : p ∈ upper) :
    ext (g 0) p * ext (g 1) p * (shear (ext (g 2)) p * shear (ext (g 3)) p).trace / p.2 ^ 2
      = ∫ q : Quad, 72 / Real.pi ^ 4 * quadFun g p q := by
  have hz : 0 < p.2 := hp
  have c (i) := (hg.smooth i).continuous
  have I0 := kernel_mul_integrable (cont_pk hp) (c 0) (hg.compact 0)
  have I1 := kernel_mul_integrable (cont_pk hp) (c 1) (hg.compact 1)
  have X (i) := kernel_mul_integrable (cont_kxx hp) (c i) (hg.compact i)
  have Y (i) := kernel_mul_integrable (cont_kxy hp) (c i) (hg.compact i)
  have e (q : Quad) : 72 / Real.pi ^ 4 * quadFun g p q
      = 2 / p.2 ^ 2 * ((pk p.2 (p.1 - q.1) * g 0 q.1) * ((pk p.2 (p.1 - q.2.1) * g 1 q.2.1)
          * ((kxx p.2 (p.1 - q.2.2.1) * g 2 q.2.2.1) * (kxx p.2 (p.1 - q.2.2.2) * g 3 q.2.2.2)))
        + (pk p.2 (p.1 - q.1) * g 0 q.1) * ((pk p.2 (p.1 - q.2.1) * g 1 q.2.1)
          * ((kxy p.2 (p.1 - q.2.2.1) * g 2 q.2.2.1)
            * (kxy p.2 (p.1 - q.2.2.2) * g 3 q.2.2.2)))) := by
    unfold quadFun
    rw [mul_left_comm, ← kernel_prod hp]
    ring
  simp only [e]
  rw [integral_const_mul, integral_add (quad_integrable I0 I1 (X 2) (X 3))
    (quad_integrable I0 I1 (Y 2) (Y 3)),
    quad_integral (fun x => pk p.2 (p.1 - x) * g 0 x) (fun x => pk p.2 (p.1 - x) * g 1 x)
      (fun x => kxx p.2 (p.1 - x) * g 2 x) (fun x => kxx p.2 (p.1 - x) * g 3 x),
    quad_integral (fun x => pk p.2 (p.1 - x) * g 0 x) (fun x => pk p.2 (p.1 - x) * g 1 x)
      (fun x => kxy p.2 (p.1 - x) * g 2 x) (fun x => kxy p.2 (p.1 - x) * g 3 x),
    ← ext_kernel (g 0) hp, ← ext_kernel (g 1) hp,
    ← xx_kernel (hg.smooth 2) (hg.compact 2) hp, ← xx_kernel (hg.smooth 3) (hg.compact 3) hp,
    ← xy_kernel (hg.smooth 2) (hg.compact 2) hp, ← xy_kernel (hg.smooth 3) (hg.compact 3) hp,
    shear_form (hg.smooth 2) (hg.compact 2) p hp, shear_form (hg.smooth 3) (hg.compact 3) p hp]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-! ### Absolute integrability over the bulk point and the four tooth points -/

lemma quadFun_measurable (hg : Teeth g) :
    Measurable fun x : Plane × Quad => quadFun g x.1 x.2 := by
  have m (i) := (hg.smooth i).continuous.measurable
  have h : Measurable fun x : Plane × Quad => kern x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 x.1 := by
    unfold kern shearNum
    fun_prop
  unfold quadFun
  exact ((((m 0).comp (by fun_prop)).mul ((m 1).comp (by fun_prop))).mul
    ((m 2).comp (by fun_prop))).mul ((m 3).comp (by fun_prop)) |>.mul h

/-- The majorant: `z⁻⁶` times the product of the four kernels of `ext`, times the profiles. -/
def quadMaj (g : Fin 4 → ℝ → ℝ) (p : Plane) (q : Quad) : ℝ :=
  (p.2 ^ 6)⁻¹ * ((pk p.2 (p.1 - q.1) * g 0 q.1) * ((pk p.2 (p.1 - q.2.1) * g 1 q.2.1)
    * ((pk p.2 (p.1 - q.2.2.1) * g 2 q.2.2.1) * (pk p.2 (p.1 - q.2.2.2) * g 3 q.2.2.2))))

lemma quadMaj_nonneg (hg : Teeth g) {p : Plane} (hp : p ∈ upper) (q : Quad) :
    0 ≤ quadMaj g p q := by
  have hz : 0 < p.2 := hp
  have k := pk_nonneg hz
  have n := hg.nonneg
  exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (k _) (n 0 _))
    (mul_nonneg (mul_nonneg (k _) (n 1 _))
      (mul_nonneg (mul_nonneg (k _) (n 2 _)) (mul_nonneg (k _) (n 3 _)))))

/-- The integral of the majorant over the tooth points is `Φ₁ Φ₂ Φ₃ Φ₄ / z⁶`, so the majorant is
integrable by Tonelli's theorem. -/
lemma quadMaj_integrable (hg : Teeth g) :
    Integrable (fun x : Plane × Quad => quadMaj g x.1 x.2)
      ((volume.restrict upper).prod volume) := by
  have m (i) := (hg.smooth i).continuous.measurable
  have I {p : Plane} (hp : p ∈ upper) (i) :=
    kernel_mul_integrable (cont_pk hp) (hg.smooth i).continuous (hg.compact i)
  have mk : Measurable fun x : Plane × ℝ => pk x.1.2 (x.1.1 - x.2) := by
    unfold pk; fun_prop
  have mf (i : Fin 4) (f : Plane × Quad → ℝ) (hf : Measurable f) :
      Measurable fun x : Plane × Quad => pk x.1.2 (x.1.1 - f x) * g i (f x) :=
    (mk.comp (measurable_fst.prodMk hf)).mul ((m i).comp hf)
  have hm : Measurable fun x : Plane × Quad => quadMaj g x.1 x.2 := by
    unfold quadMaj
    exact ((measurable_fst.snd.pow_const 6).inv).mul ((mf 0 (·.2.1) (by fun_prop)).mul
      ((mf 1 (·.2.2.1) (by fun_prop)).mul ((mf 2 (·.2.2.2.1) (by fun_prop)).mul
        (mf 3 (·.2.2.2.2) (by fun_prop)))))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with p hp
    exact (quad_integrable (I hp 0) (I hp 1) (I hp 2) (I hp 3)).const_mul _
  refine (four_ext_integrable hg).congr ?_
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with p hp
  have e : ∀ q, ‖quadMaj g p q‖ = quadMaj g p q := fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (quadMaj_nonneg hg hp q)]
  simp only [e]
  unfold quadMaj
  rw [integral_const_mul, quad_integral (fun x => pk p.2 (p.1 - x) * g 0 x)
    (fun x => pk p.2 (p.1 - x) * g 1 x) (fun x => pk p.2 (p.1 - x) * g 2 x)
    (fun x => pk p.2 (p.1 - x) * g 3 x), ← ext_kernel (g 0) hp, ← ext_kernel (g 1) hp,
    ← ext_kernel (g 2) hp, ← ext_kernel (g 3) hp]
  ring

lemma abs_quadFun_le (hg : Teeth g) {p : Plane} (hp : p ∈ upper) (q : Quad) :
    |quadFun g p q| ≤ (Real.pi / 2) ^ 4 * quadMaj g p q := by
  have n := hg.nonneg
  have hw : 0 ≤ g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (n 0 _) (n 1 _)) (n 2 _)) (n 3 _)
  unfold quadFun quadMaj
  rw [abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (abs_kern_le _ _ _ _ hp) hw).trans_eq ?_
  ring

/-- **Absolute integrability** of the integrand of (12) over the bulk point and the four tooth
points together. -/
theorem quadFun_integrable (hg : Teeth g) :
    Integrable (fun x : Plane × Quad => quadFun g x.1 x.2)
      ((volume.restrict upper).prod volume) := by
  refine ((quadMaj_integrable hg).const_mul ((Real.pi / 2) ^ 4)).mono'
    (quadFun_measurable hg).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) isOpen_upper.measurableSet)] with x hx
  exact abs_quadFun_le hg hx x.2

lemma integral_quadFun (g : Fin 4 → ℝ → ℝ) (q : Quad) :
    ∫ p in upper, quadFun g p q = g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
      * pointKernel q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold quadFun pointKernel
  rw [integral_const_mul]

end Fubini

open Fubini

/-! ### The main statements -/

/-- The outer integrand in `overlap_eq` is integrable over `ℝ⁴`. -/
theorem overlap_integrand_integrable {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    Integrable fun q : ℝ × ℝ × ℝ × ℝ => g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
      * pointKernel q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have h := (quadFun_integrable hg).integral_prod_right
  simp only [integral_quadFun] at h
  exact h

/-- **The integral (12) as an average over one point in each tooth** of the integral for four point
teeth. -/
theorem overlap_eq {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    shearOverlap g = 72 / Real.pi ^ 4 *
      ∫ q : ℝ × ℝ × ℝ × ℝ, g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
        * pointKernel q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have h1 : shearOverlap g = ∫ p in upper, ∫ q : Quad, 72 / Real.pi ^ 4 * quadFun g p q := by
    unfold shearOverlap
    exact setIntegral_congr_fun isOpen_upper.measurableSet fun p hp => overlap_pointwise hg hp
  have h2 := integral_integral_swap (f := fun (p : Plane) (q : Quad) => quadFun g p q)
    (quadFun_integrable hg)
  rw [h1]
  simp only [integral_const_mul]
  rw [h2]
  simp only [integral_quadFun]

/-- If the integral for point teeth is positive for all points of the four teeth, then so is the
integral (12) for the teeth themselves. -/
theorem overlap_pos {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (hne : ∀ i, g i ≠ 0)
    (hK : ∀ a ∈ tsupport (g 0), ∀ b ∈ tsupport (g 1), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      0 < pointKernel a b s t) : 0 < shearOverlap g := by
  rw [overlap_eq hg]
  refine mul_pos (by have := Real.pi_pos; positivity) ?_
  have n := hg.nonneg
  have w (q : Quad) : 0 ≤ g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (n 0 _) (n 1 _)) (n 2 _)) (n 3 _)
  have key (q : Quad) (hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 ≠ 0) :
      0 < pointKernel q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [mul_ne_zero_iff] at hq
    exact hK _ (subset_tsupport _ hq.1.1.1) _ (subset_tsupport _ hq.1.1.2)
      _ (subset_tsupport _ hq.1.2) _ (subset_tsupport _ hq.2)
  rw [integral_pos_iff_support_of_nonneg _ (overlap_integrand_integrable hg)]
  · -- the support contains the nonempty open set where all four profiles are nonzero
    have c (i) := (hg.smooth i).continuous
    have ho : IsOpen {q : Quad | g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 ≠ 0} := by
      refine isOpen_ne_fun ?_ continuous_const
      exact ((((c 0).comp (by fun_prop)).mul ((c 1).comp (by fun_prop))).mul
        ((c 2).comp (by fun_prop))).mul ((c 3).comp (by fun_prop))
    choose x hx using fun i => Function.ne_iff.1 (hne i)
    refine (ho.measure_pos volume ⟨(x 0, x 1, x 2, x 3), ?_⟩).trans_le (measure_mono ?_)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2)) (hx 3)
    · exact fun q hq => mul_ne_zero hq (key q hq).ne'
  · intro q
    by_cases hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 = 0
    · simp only [Pi.zero_apply, hq, zero_mul, le_refl]
    · exact mul_nonneg (w q) (key q hq).le

end CleanHRT.TwoTeeth

-- `#print axioms` for `overlap_eq`, `overlap_pos`, `overlap_integrand_integrable`:
-- [propext, Classical.choice, Quot.sound]
