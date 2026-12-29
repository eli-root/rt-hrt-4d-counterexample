import CleanExist.EndsBdd

/-! # Piece B: the weight `z² ρ^(-5/4)` is a supersolution -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

def endRho (s : Plane) : ℝ := 1 + s.1 ^ 2 + s.2 ^ 2
def endR (s : Plane) : ℝ := endRho s ^ (-(5 / 4) : ℝ)

lemma rho_ge_one (s : Plane) : 1 ≤ endRho s := by unfold endRho; nlinarith [sq_nonneg s.1, sq_nonneg s.2]
lemma rho_pos (s : Plane) : 0 < endRho s := one_pos.trans_le (rho_ge_one s)
lemma rr_pos (s : Plane) : 0 < endR s := Real.rpow_pos_of_pos (rho_pos s) _
lemma rr_le_one (s : Plane) : endR s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (rho_ge_one s) (by norm_num)
lemma endWeight_eq (s : Plane) : endWeight s = s.2 ^ 2 * endR s := rfl

lemma rho_cd : ContDiff ℝ 2 endRho := by unfold endRho; fun_prop
lemma rr_cd : ContDiff ℝ 2 endR := rho_cd.rpow_const_of_ne fun s => (rho_pos s).ne'
lemma endWeight_cd : ContDiff ℝ 2 endWeight := (contDiff_snd.pow 2).mul rr_cd

lemma rho_d0 (s : Plane) : HasDerivAt (fun t => endRho (t, s.2)) (2 * s.1) s.1 :=
  ((((hasDerivAt_id s.1).pow 2).const_add 1).add_const (s.2 ^ 2)).congr_deriv (by simp)
lemma rho_d1 (s : Plane) : HasDerivAt (fun t => endRho (s.1, t)) (2 * s.2) s.2 :=
  (((hasDerivAt_id s.2).pow 2).const_add (1 + s.1 ^ 2)).congr_deriv (by simp)

lemma rr_d0 (s : Plane) : HasDerivAt (fun t => endR (t, s.2)) (-(5 / 2) * s.1 * endR s / endRho s) s.1 := by
  refine ((rho_d0 s).rpow_const (p := (-(5 / 4) : ℝ)) (Or.inl (rho_pos _).ne')).congr_deriv ?_
  rw [Real.rpow_sub_one (rho_pos _).ne']
  simp only [endR, Prod.mk.eta]; ring
lemma rr_d1 (s : Plane) : HasDerivAt (fun t => endR (s.1, t)) (-(5 / 2) * s.2 * endR s / endRho s) s.2 := by
  refine ((rho_d1 s).rpow_const (p := (-(5 / 4) : ℝ)) (Or.inl (rho_pos _).ne')).congr_deriv ?_
  rw [Real.rpow_sub_one (rho_pos _).ne']
  simp only [endR, Prod.mk.eta]; ring

lemma pd1_W : pd 1 endWeight
    = fun s => 2 * s.2 * endR s - 5 / 2 * s.2 ^ 3 * endR s / endRho s := by
  ext s
  refine pd1_of_line (cd2_diff endWeight_cd.contDiffAt) ?_
  refine (((hasDerivAt_id s.2).pow 2).mul (rr_d1 s)).congr_deriv ?_
  simp; ring

lemma pd0_W : pd 0 endWeight = fun s => -(5 / 2) * s.1 * s.2 ^ 2 * endR s / endRho s := by
  ext s
  refine pd0_of_line (cd2_diff endWeight_cd.contDiffAt) ?_
  exact ((rr_d0 s).const_mul (s.2 ^ 2)).congr_deriv (by ring)

lemma pd00_W (s : Plane) : pd 0 (pd 0 endWeight) s
    = s.2 ^ 2 * endR s * (-(5 / 2) / endRho s + 45 / 4 * s.1 ^ 2 / endRho s ^ 2) := by
  have h := differentiableAt_pd (s := s) endWeight_cd.contDiffAt 0
  rw [pd0_W] at h ⊢
  refine pd0_of_line h ?_
  have hr := (rho_pos s).ne'
  refine ((((((hasDerivAt_id s.1).const_mul (-(5 / 2) : ℝ)).mul_const (s.2 ^ 2)).mul
    (rr_d0 s)).div (rho_d0 s) hr)).congr_deriv ?_
  simp only [id, Pi.mul_apply, Prod.mk.eta]; field_simp; ring

lemma pd01_W (s : Plane) : pd 0 (pd 1 endWeight) s
    = s.1 * s.2 * endR s * (-5 / endRho s + 45 / 4 * s.2 ^ 2 / endRho s ^ 2) := by
  have h := differentiableAt_pd (s := s) endWeight_cd.contDiffAt 1
  rw [pd1_W] at h ⊢
  refine pd0_of_line h ?_
  have hr := (rho_pos s).ne'
  refine (((rr_d0 s).const_mul (2 * s.2)).sub
    (((rr_d0 s).const_mul (5 / 2 * s.2 ^ 3)).div (rho_d0 s) hr)).congr_deriv ?_
  simp only [Prod.mk.eta]; field_simp; ring

lemma pd11_W (s : Plane) : pd 1 (pd 1 endWeight) s
    = endR s * (2 - 25 / 2 * s.2 ^ 2 / endRho s + 45 / 4 * s.2 ^ 4 / endRho s ^ 2) := by
  have h := differentiableAt_pd (s := s) endWeight_cd.contDiffAt 1
  rw [pd1_W] at h ⊢
  refine pd1_of_line h ?_
  have hr := (rho_pos s).ne'
  refine ((((hasDerivAt_id s.2).const_mul (2 : ℝ)).mul (rr_d1 s)).sub
    ((((((hasDerivAt_id s.2).pow 3).const_mul (5 / 2 : ℝ))).mul (rr_d1 s)).div
      (rho_d1 s) hr)).congr_deriv ?_
  simp only [id, Prod.mk.eta]; field_simp; simp; ring

/-- `P W ≤ -(1/4) ρ^(-5/4)`. -/
lemma graphOp_W {f : Plane → ℝ × ℝ} {s : Plane} (hs : s ∈ upper)
    (hq : ∀ a b, |qq f a b s| ≤ 1 / 1000) : graphOp f endWeight s ≤ -(1 / 4) * endR s := by
  have hz : 0 < s.2 := hs
  have hρ := rho_pos s
  have hr := rr_pos s
  have hq' : ∀ a b, |qq f a b s| ≤ 1 / 100 := fun a b => (hq a b).trans (by norm_num)
  have hd := det_bounds (hq' 0 0) (hq' 1 1) (hq' 0 1)
  unfold graphOp
  rw [pd00_W, pd01_W, pd11_W, pd1_W]
  set α := s.1 ^ 2 / endRho s with hα
  set β := s.2 ^ 2 / endRho s with hβ
  set γ := s.1 * s.2 / endRho s with hγ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hab : α + β ≤ 1 := by
    rw [hα, hβ, ← add_div, div_le_one hρ]; unfold endRho; linarith
  have hγ1 : |γ| ≤ 1 / 2 := by
    rw [hγ, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, abs_le]
    unfold endRho
    constructor <;> nlinarith [sq_nonneg (s.1 + s.2), sq_nonneg (s.1 - s.2)]
  have e1 : s.2 ^ 2 * endR s * (-(5 / 2) / endRho s + 45 / 4 * s.1 ^ 2 / endRho s ^ 2)
      = endR s * (β * (-(5 / 2) + 45 / 4 * α)) := by rw [hα, hβ]; field_simp
  have e2 : s.1 * s.2 * endR s * (-5 / endRho s + 45 / 4 * s.2 ^ 2 / endRho s ^ 2)
      = endR s * (γ * (-5 + 45 / 4 * β)) := by rw [hγ, hβ]; field_simp
  have e3 : endR s * (2 - 25 / 2 * s.2 ^ 2 / endRho s + 45 / 4 * s.2 ^ 4 / endRho s ^ 2)
      = endR s * (2 - 25 / 2 * β + 45 / 4 * β ^ 2) := by rw [hβ]; field_simp
  have e4 : (2 * s.2 * endR s - 5 / 2 * s.2 ^ 3 * endR s / endRho s) / s.2
      = endR s * (2 - 5 / 2 * β) := by rw [hβ]; field_simp
  simp only [e1, e2, e3, e4]
  generalize α = α at *
  generalize β = β at *
  generalize γ = γ at *
  set a := qq f 0 0 s
  set b := qq f 1 1 s
  set c := qq f 0 1 s
  set D := (1 + a) * (1 + b) - c ^ 2 with hD
  have m : ∀ x y A B : ℝ, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun x y A B hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have b1 : |β * (-(5 / 2) + 45 / 4 * α)| ≤ 1 * 9 := by
    apply m
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have b2 : |γ * (-5 + 45 / 4 * β)| ≤ 1 / 2 * 7 := by
    apply m _ _ _ _ hγ1
    rw [abs_le]; constructor <;> linarith
  have b3 : |2 - 25 / 2 * β + 45 / 4 * β ^ 2| ≤ 14 := by
    rw [abs_le]; constructor <;> nlinarith
  have b4 : |2 - 5 / 2 * β| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have c1 := (abs_le.1 (m _ _ _ _ (hq 1 1) b1)).2
  have c2 := (abs_le.1 (m _ _ _ _ (hq 0 1) b2)).1
  have c3 := (abs_le.1 (m _ _ _ _ (hq 0 0) b3)).2
  have c4 := (abs_le.1 (m _ _ _ _ hd b4)).1
  have main : (1 + b) * (β * (-(5 / 2) + 45 / 4 * α)) - 2 * c * (γ * (-5 + 45 / 4 * β))
      + (1 + a) * (2 - 25 / 2 * β + 45 / 4 * β ^ 2) - 2 * D * (2 - 5 / 2 * β) ≤ -(1 / 4) := by
    have l0 : β * (-(5 / 2) + 45 / 4 * α) + (2 - 25 / 2 * β + 45 / 4 * β ^ 2)
        - 2 * (2 - 5 / 2 * β) ≤ -(3 / 4) := by nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left main hr.le
  linarith

/-- The weights at two points of a square of half-side `z/8` are comparable. -/
lemma rr_compare {s t : Plane} (hs : 0 < s.2) (h1 : |t.1 - s.1| ≤ s.2 / 8)
    (h2 : |t.2 - s.2| ≤ s.2 / 8) : endR t ≤ 9 / 4 * endR s := by
  have hρ : endRho s ≤ 3 / 2 * endRho t := by
    rw [abs_le] at h1 h2
    have a1 : s.2 ≤ 8 / 7 * t.2 := by linarith
    have a2 : s.2 ^ 2 ≤ 64 / 49 * t.2 ^ 2 := by nlinarith
    have a3 : (t.1 - s.1) ^ 2 ≤ s.2 ^ 2 / 64 := by nlinarith
    unfold endRho
    nlinarith [sq_nonneg (t.1 + 8 * (t.1 - s.1)), sq_nonneg t.1]
  have h3 : (3 / 2 * endRho t) ^ (-(5 / 4) : ℝ) ≤ endR s :=
    Real.rpow_le_rpow_of_nonpos (rho_pos s) hρ (by norm_num)
  rw [Real.mul_rpow (by norm_num) (rho_pos t).le] at h3
  have h4 : (4 / 9 : ℝ) ≤ (3 / 2 : ℝ) ^ (-(5 / 4) : ℝ) := by
    have : (3 / 2 : ℝ) ^ (-2 : ℝ) ≤ (3 / 2 : ℝ) ^ (-(5 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    refine le_trans (le_of_eq ?_) this
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have h5 := mul_le_mul_of_nonneg_right h4 (rr_pos t).le
  have h6 : (3 / 2 : ℝ) ^ (-(5 / 4) : ℝ) * endR t ≤ endR s := h3
  linarith

end CleanHRT
