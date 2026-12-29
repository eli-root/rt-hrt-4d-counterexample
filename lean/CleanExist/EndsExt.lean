import CleanExist.EndsWeight

/-! # Piece B: bounds for the reference extension `c(y) / (1+z²)²` -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- One component of the edge data, with bounds `L` and support radius `R`. -/
structure CompData (R L : ℝ) (c : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 c
  b0 : ∀ y, |c y| ≤ L
  b1 : ∀ y, |deriv c y| ≤ L
  b2 : ∀ y, |deriv (deriv c) y| ≤ L
  supp : ∀ y, R < |y| → c y = 0

def cext (c : ℝ → ℝ) (s : Plane) : ℝ := c s.1 / (1 + s.2 ^ 2) ^ 2

variable {R L : ℝ} {c : ℝ → ℝ}

lemma CompData.L_nonneg (h : CompData R L c) : 0 ≤ L := (abs_nonneg _).trans (h.b0 0)

lemma CompData.supp1 (h : CompData R L c) (y : ℝ) (hy : R < |y|) : deriv c y = 0 := by
  have : c =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with t ht
    exact h.supp t ht
  rw [this.deriv_eq]; simp

lemma CompData.supp2 (h : CompData R L c) (y : ℝ) (hy : R < |y|) : deriv (deriv c) y = 0 := by
  have : deriv c =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with t ht
    exact h.supp1 t ht
  rw [this.deriv_eq]; simp

lemma CompData.d0 (h : CompData R L c) (y : ℝ) : HasDerivAt c (deriv c y) y :=
  (h.smooth.differentiable (by norm_num) y).hasDerivAt

lemma CompData.d1 (h : CompData R L c) (y : ℝ) : HasDerivAt (deriv c) (deriv (deriv c) y) y := by
  have : ContDiff ℝ 1 (deriv c) := by
    have h2 : ContDiff ℝ (1 + 1) c := by simpa [one_add_one_eq_two] using h.smooth
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  exact (this.differentiable (by norm_num) y).hasDerivAt

lemma CompData.cd (h : CompData R L c) : ContDiff ℝ 2 (cext c) := by
  unfold cext
  exact (h.smooth.comp contDiff_fst).div (by fun_prop) fun s => by positivity

lemma opz_d (z : ℝ) : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * z) z :=
  (((hasDerivAt_id z).pow 2).const_add 1).congr_deriv (by simp)

lemma CompData.pd0 (h : CompData R L c) :
    pd 0 (cext c) = fun s => deriv c s.1 / (1 + s.2 ^ 2) ^ 2 := by
  ext s
  exact pd0_of_line (cd2_diff h.cd.contDiffAt) ((h.d0 s.1).div_const _)

lemma CompData.pd1 (h : CompData R L c) :
    pd 1 (cext c) = fun s => c s.1 * (-4 * s.2 / (1 + s.2 ^ 2) ^ 3) := by
  ext s
  refine pd1_of_line (cd2_diff h.cd.contDiffAt) ?_
  have hp : (1 + s.2 ^ 2) ≠ 0 := by positivity
  refine ((hasDerivAt_const s.2 (c s.1)).div ((opz_d s.2).pow 2) (pow_ne_zero 2 hp)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp; simp; ring

lemma CompData.pd00 (h : CompData R L c) (s : Plane) :
    CleanHRT.pd 0 (CleanHRT.pd 0 (cext c)) s = deriv (deriv c) s.1 / (1 + s.2 ^ 2) ^ 2 := by
  have hd := differentiableAt_pd (s := s) h.cd.contDiffAt 0
  rw [h.pd0] at hd ⊢
  exact pd0_of_line hd ((h.d1 s.1).div_const _)

lemma CompData.pd01 (h : CompData R L c) (s : Plane) :
    CleanHRT.pd 0 (CleanHRT.pd 1 (cext c)) s = deriv c s.1 * (-4 * s.2 / (1 + s.2 ^ 2) ^ 3) := by
  have hd := differentiableAt_pd (s := s) h.cd.contDiffAt 1
  rw [h.pd1] at hd ⊢
  exact pd0_of_line hd ((h.d0 s.1).mul_const _)

lemma CompData.pd11 (h : CompData R L c) (s : Plane) :
    CleanHRT.pd 1 (CleanHRT.pd 1 (cext c)) s
      = c s.1 * ((-4 + 20 * s.2 ^ 2) / (1 + s.2 ^ 2) ^ 4) := by
  have hd := differentiableAt_pd (s := s) h.cd.contDiffAt 1
  rw [h.pd1] at hd ⊢
  have hp : (1 + s.2 ^ 2) ≠ 0 := by positivity
  refine pd1_of_line hd ?_
  refine ((((hasDerivAt_id s.2).const_mul (-4 : ℝ)).div ((opz_d s.2).pow 3)
    (pow_ne_zero 3 hp)).const_mul (c s.1)).congr_deriv ?_
  simp only [Pi.pow_apply, id]
  field_simp; simp; ring

/-- The constant for a support radius. -/
def DR (R : ℝ) : ℝ := 24 * (1 + R ^ 2) ^ 2

lemma DR_pos (R : ℝ) : 0 < DR R := by unfold DR; positivity

lemma cext_factor (s : Plane) (h : |s.1| ≤ R) :
    1 / (1 + s.2 ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 * endR s := by
  have h0 : s.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h1 : endRho s ≤ (1 + R ^ 2) * (1 + s.2 ^ 2) := by
    unfold endRho; nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg s.2)]
  have h2 : (endRho s ^ 2)⁻¹ ≤ endR s := by
    have : endRho s ^ (-2 : ℝ) ≤ endR s :=
      Real.rpow_le_rpow_of_exponent_le (rho_ge_one s) (by norm_num)
    rwa [Real.rpow_neg (rho_pos s).le, Real.rpow_two] at this
  have h3 : 1 / (1 + s.2 ^ 2) ^ 2 ≤ (1 + R ^ 2) ^ 2 * (endRho s ^ 2)⁻¹ := by
    have := rho_pos s
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ this.le h1 2
    rw [mul_pow] at this
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- If `|a| ≤ L` vanishes off the support and `|m| ≤ 24 t/(1+z²)²` then `|a m| ≤ D L t r`. -/
lemma cext_bound {a m t : ℝ} {s : Plane} (hL : 0 ≤ L) (ha : |a| ≤ L) (hs : R < |s.1| → a = 0)
    (ht : 0 ≤ t) (hm : |m| ≤ 24 * t * (1 / (1 + s.2 ^ 2) ^ 2)) : |a * m| ≤ DR R * L * (t * endR s) := by
  have hr := rr_pos s
  have hD := DR_pos R
  by_cases h : R < |s.1|
  · rw [hs h]; simp; positivity
  · have h1 := cext_factor s (not_lt.1 h)
    rw [abs_mul]
    calc |a| * |m| ≤ L * (24 * t * ((1 + R ^ 2) ^ 2 * endR s)) :=
          mul_le_mul ha (hm.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
            (abs_nonneg _) hL
      _ = _ := by unfold DR; ring

section
variable (h : CompData R L c) {s : Plane} (hs : s ∈ upper)
include h

lemma CompData.e0 : |CleanHRT.pd 0 (cext c) s| ≤ DR R * L * endR s := by
  rw [h.pd0]
  have := cext_bound (R := R) (m := 1 / (1 + s.2 ^ 2) ^ 2) (t := 1) h.L_nonneg (h.b1 s.1) (h.supp1 s.1)
    zero_le_one (by rw [abs_of_pos (by positivity)]; have : 0 < 1 / (1 + s.2 ^ 2) ^ 2 := by positivity
                    linarith)
  simpa [div_eq_mul_inv] using this

include hs in
lemma CompData.e1 : |CleanHRT.pd 1 (cext c) s| ≤ DR R * L * (s.2 * endR s) := by
  rw [h.pd1]
  have hz : 0 < s.2 := hs
  refine cext_bound (R := R) h.L_nonneg (h.b0 s.1) (h.supp s.1) hz.le ?_
  rw [abs_div, abs_of_pos (a := (1 + s.2 ^ 2) ^ 3) (by positivity), abs_mul, abs_of_pos hz,
    mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + s.2 ^ 2) ^ 3 = (1 + s.2 ^ 2) ^ 2 * (1 + s.2 ^ 2) := by ring
  rw [this]
  have h4 : |(-4 : ℝ)| = 4 := by norm_num
  rw [h4]
  have : 0 < s.2 * (1 + s.2 ^ 2) ^ 2 := by positivity
  nlinarith [mul_nonneg this.le (sq_nonneg s.2)]

lemma CompData.e00 : |CleanHRT.pd 0 (CleanHRT.pd 0 (cext c)) s| ≤ DR R * L * endR s := by
  rw [h.pd00]
  have := cext_bound (R := R) (m := 1 / (1 + s.2 ^ 2) ^ 2) (t := 1) h.L_nonneg (h.b2 s.1) (h.supp2 s.1)
    zero_le_one (by rw [abs_of_pos (by positivity)]; have : 0 < 1 / (1 + s.2 ^ 2) ^ 2 := by positivity
                    linarith)
  simpa [div_eq_mul_inv] using this

include hs in
lemma CompData.e01 : |CleanHRT.pd 0 (CleanHRT.pd 1 (cext c)) s| ≤ DR R * L * endR s := by
  rw [h.pd01]
  have hz : 0 < s.2 := hs
  have := cext_bound (R := R) (m := -4 * s.2 / (1 + s.2 ^ 2) ^ 3) (t := 1) (s := s) h.L_nonneg
    (h.b1 s.1) (h.supp1 s.1) zero_le_one ?_
  · simpa using this
  rw [abs_div, abs_of_pos (a := (1 + s.2 ^ 2) ^ 3) (by positivity), abs_mul, abs_of_pos hz,
    mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + s.2 ^ 2) ^ 3 = (1 + s.2 ^ 2) ^ 2 * (1 + s.2 ^ 2) := by ring
  rw [this]
  have h4 : |(-4 : ℝ)| = 4 := by norm_num
  rw [h4]
  have h5 : 0 < (1 + s.2 ^ 2) ^ 2 := by positivity
  nlinarith [mul_nonneg h5.le (sq_nonneg (s.2 - 1)), mul_nonneg h5.le (sq_nonneg s.2)]

lemma CompData.e11 : |CleanHRT.pd 1 (CleanHRT.pd 1 (cext c)) s| ≤ DR R * L * endR s := by
  rw [h.pd11]
  have := cext_bound (R := R) (m := (-4 + 20 * s.2 ^ 2) / (1 + s.2 ^ 2) ^ 4) (t := 1) (s := s)
    h.L_nonneg (h.b0 s.1) (h.supp s.1) zero_le_one ?_
  · simpa using this
  rw [abs_div, abs_of_pos (a := (1 + s.2 ^ 2) ^ 4) (by positivity),
    mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + s.2 ^ 2) ^ 4 = (1 + s.2 ^ 2) ^ 2 * (1 + s.2 ^ 2) ^ 2 := by ring
  rw [this, ← mul_assoc]
  have h5 : 0 < (1 + s.2 ^ 2) ^ 2 := by positivity
  have h6 : |-4 + 20 * s.2 ^ 2| ≤ 24 * 1 * (1 + s.2 ^ 2) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s.2, sq_nonneg (s.2 ^ 2)]
  nlinarith

include hs in
/-- `|P E| ≤ 6 D L r`. -/
lemma CompData.graphOp_le {f : Plane → ℝ × ℝ} (hq : ∀ a b, |qq f a b s| ≤ 1 / 100) :
    |graphOp f (cext c) s| ≤ 6 * (DR R * L * endR s) := by
  have hz : 0 < s.2 := hs
  have a1 := h.e00 (s := s)
  have a2 := h.e01 hs
  have a3 := h.e11 (s := s)
  have a4 : |CleanHRT.pd 1 (cext c) s / s.2| ≤ DR R * L * endR s := by
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]; linarith [h.e1 hs]
  have hd := det_bounds (hq 0 0) (hq 1 1) (hq 0 1)
  have m : ∀ x y A B : ℝ, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun x y A B hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have b0 := m _ _ _ _ (hq 1 1) a1
  have b1 := m _ _ _ _ (hq 0 1) a2
  have b2 := m _ _ _ _ (hq 0 0) a3
  have b3 := m _ _ _ _ hd a4
  unfold graphOp
  rw [abs_le] at *
  constructor <;> linarith

include hs in
lemma CompData.near : |cext c s - c s.1| ≤ L * (2 * s.2) := by
  have hz : 0 < s.2 := hs
  have e : cext c s - c s.1 = c s.1 * (1 / (1 + s.2 ^ 2) ^ 2 - 1) := by unfold cext; ring
  rw [e, abs_mul]
  refine mul_le_mul (h.b0 _) ?_ (abs_nonneg _) h.L_nonneg
  have h1 : 1 / (1 + s.2 ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg s.2, sq_nonneg (s.2 ^ 2)]
  have h2 : 1 - 2 * s.2 ≤ 1 / (1 + s.2 ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have p1 := mul_nonneg hz.le (sq_nonneg (s.2 - 1))
    have p2 := mul_nonneg (pow_pos hz 3).le (sq_nonneg (s.2 - 1))
    have p3 : 0 < s.2 ^ 3 := by positivity
    have p4 : 0 < s.2 ^ 5 := by positivity
    nlinarith
  rw [abs_le]; constructor <;> linarith

end

end CleanHRT
