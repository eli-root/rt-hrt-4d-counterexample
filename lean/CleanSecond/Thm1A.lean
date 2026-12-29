import CleanSecond.Iface

/-! Piece F2, part A: pointwise algebra. `x`: slopes of the light-ray surface, `y`: of the HRT
surface, `l`: of the common first-order part; `a = z/ρ²`, `b = z²/ρ³`, `m = h³ a`. -/
open Set
set_option linter.unusedSectionVars false
noncomputable section
namespace CleanHRT
namespace F2
open Slope

lemma prod_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma err_le {E m p q r k t t' : ℝ} (hE : 1 ≤ E) (hm : 0 ≤ m) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : 0 ≤ t)
    (h1 : p ≤ E * m) (h2 : p * q ≤ E ^ 2 * m ^ 2) (h3 : t ≤ E) (h4 : t * k ≤ E ^ 2 * m)
    (h5 : t * t' ≤ E ^ 2 * m ^ 2) :
    p * (q + r) + t * (t' + p * q + (k + p + r) * (p + r)) + t * (k + r) * (p + r)
      ≤ 16 * E ^ 3 * (m ^ 2 + r ^ 2) := by
  have E0 : 0 ≤ E := by linarith
  have e12 : E ≤ E ^ 2 := by nlinarith
  have e23 : E ^ 2 ≤ E ^ 3 := by nlinarith [sq_nonneg E]
  have mr : m * r ≤ (m ^ 2 + r ^ 2) / 2 := by nlinarith [sq_nonneg (m - r)]
  have m2 := sq_nonneg m
  have r2 := sq_nonneg r
  have mr0 := mul_nonneg hm hr
  have a1 : p * r ≤ E ^ 3 * ((m ^ 2 + r ^ 2) / 2) := by
    calc p * r ≤ E * m * r := by gcongr
      _ = E * (m * r) := by ring
      _ ≤ _ := by gcongr; linarith
  have a2 : t * (p * q) ≤ E ^ 3 * m ^ 2 := by
    calc t * (p * q) ≤ t * (E ^ 2 * m ^ 2) := by gcongr
      _ ≤ E * (E ^ 2 * m ^ 2) := by gcongr
      _ = _ := by ring
  have a3 : t * k * (p + r) ≤ E ^ 3 * m ^ 2 + E ^ 3 * ((m ^ 2 + r ^ 2) / 2) := by
    calc t * k * (p + r) ≤ E ^ 2 * m * (E * m + r) := by gcongr
      _ = E ^ 3 * m ^ 2 + E ^ 2 * (m * r) := by ring
      _ ≤ _ := by gcongr
  have a4 : t * (p + r) ^ 2 ≤ 2 * E ^ 3 * (m ^ 2 + r ^ 2) := by
    have h : (p + r) ^ 2 ≤ 2 * E ^ 2 * (m ^ 2 + r ^ 2) := by
      have h6 : p ^ 2 ≤ E ^ 2 * m ^ 2 := by rw [← mul_pow]; gcongr
      nlinarith [sq_nonneg (p - r), mul_nonneg (show 0 ≤ E ^ 2 - 1 by nlinarith) r2]
    calc t * (p + r) ^ 2 ≤ E * (2 * E ^ 2 * (m ^ 2 + r ^ 2)) := by gcongr
      _ = _ := by ring
  have a5 : t * r * (p + r) ≤ t * (p + r) ^ 2 := by
    rw [sq, mul_assoc]; gcongr; linarith
  have a6 : E ^ 2 * m ^ 2 ≤ E ^ 3 * m ^ 2 := by gcongr
  have a7 : 0 ≤ E ^ 3 * m ^ 2 := by positivity
  have a8 : 0 ≤ E ^ 3 * r ^ 2 := by positivity
  have e : p * (q + r) + t * (t' + p * q + (k + p + r) * (p + r)) + t * (k + r) * (p + r)
      = p * q + p * r + t * t' + t * (p * q) + 2 * (t * k * (p + r)) + t * (p + r) ^ 2
        + t * r * (p + r) := by ring
  rw [e]
  linarith

/-- The pointwise bounds at one point, with `a = z/ρ²`, `b = z²/ρ³`, `d = 1/ρ`. -/
structure Pt (C h a b d : ℝ) (x y l : X) : Prop where
  ll : ∀ i, |l i| ≤ C * h
  lc : crossLe l (C * h ^ 2 * a)
  yl : ∀ i, |y i - l i| ≤ C * h * a
  xu0 : |x 0 - l 0| ≤ C * h ^ 3 * b
  xu2 : |x 2 - l 2| ≤ C * h ^ 3 * b
  xv1 : |x 1 - l 1| ≤ C * h ^ 3 * d
  xv3 : |x 3 - l 3| ≤ C * h ^ 3 * d
  c01 : |l 0 * (x 1 - l 1)| ≤ C * h ^ 4 * b
  c03 : |l 0 * (x 3 - l 3)| ≤ C * h ^ 4 * b
  c21 : |l 2 * (x 1 - l 1)| ≤ C * h ^ 4 * b
  c23 : |l 2 * (x 3 - l 3)| ≤ C * h ^ 4 * b

section
variable {C h a b d : ℝ} {x y l : X} (H : Pt C h a b d x y l)
  (hC : 1 ≤ C) (h0 : 0 < h) (h1 : h ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (ba : b ≤ a)
  (d0 : 0 ≤ d) (d1 : d ≤ 1) (bd : b * d ≤ a ^ 2)
include H hC h0 h1 a0 a1

lemma Pt.y_le (i) : |y i| ≤ 2 * C * h := by
  have e : y i = l i + (y i - l i) := by ring
  rw [e]
  have k : C * h * a ≤ C * h := mul_le_of_le_one_right (by positivity) a1
  linarith [abs_add_le (l i) (y i - l i), H.ll i, H.yl i]

lemma Pt.y_cross : crossLe y (4 * C ^ 2 * h ^ 2 * a) := by
  have key : ∀ i j, |l i * l j| ≤ C * h ^ 2 * a → |y i * y j| ≤ 4 * C ^ 2 * h ^ 2 * a := by
    intro i j hij
    have e : y i * y j = l i * l j + l i * (y j - l j) + (y i - l i) * y j := by ring
    have k1 := prod_le (H.ll i) (H.yl j)
    have k2 := prod_le (H.yl i) (H.y_le hC h0 h1 a0 a1 j)
    have k3 : C * h ^ 2 * a ≤ C ^ 2 * h ^ 2 * a := by gcongr; nlinarith
    have s := (abs_add_le (l i * l j + l i * (y j - l j)) ((y i - l i) * y j)).trans
      (add_le_add_left (abs_add_le (l i * l j) (l i * (y j - l j))) _)
    rw [e]
    nlinarith
  obtain ⟨c1, c2, c3, c4⟩ := H.lc
  exact ⟨key _ _ c1, key _ _ c2, key _ _ c3, key _ _ c4⟩

/-- `K = flux y - y` is cubic in `h`. -/
lemma Pt.K_le {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ x : X, small x → ∀ t k : ℝ, crossLe x t → (∀ i, |x i| ≤ k) →
      ∀ i, |flux x i - x i| ≤ c * t * k) (sy : small y) (i) :
    |flux y i - y i| ≤ 8 * c * C ^ 3 * h ^ 3 * a :=
  (hK y sy _ _ (H.y_cross hC h0 h1 a0 a1) (H.y_le hC h0 h1 a0 a1) i).trans_eq (by ring)

include b0 ba d1

lemma Pt.x_le (i) : |x i| ≤ 2 * C * h := by
  have hh : h ^ 3 ≤ h := by nlinarith [mul_nonneg h0.le h0.le, mul_nonneg h0.le (sub_nonneg.2 h1)]
  have k1 : C * h ^ 3 * b ≤ C * h := by
    calc _ ≤ C * h * 1 := by gcongr; linarith
      _ = _ := by ring
  have k2 : C * h ^ 3 * d ≤ C * h := by
    calc C * h ^ 3 * d ≤ C * h ^ 3 * 1 := by gcongr
      _ ≤ C * h * 1 := by gcongr
      _ = _ := by ring
  have key : |x i - l i| ≤ C * h := by
    fin_cases i
    · exact H.xu0.trans k1
    · exact H.xv1.trans k2
    · exact H.xu2.trans k1
    · exact H.xv3.trans k2
  have e : x i = l i + (x i - l i) := by ring
  rw [e]
  linarith [abs_add_le (l i) (x i - l i), H.ll i]

lemma Pt.x_cross : crossLe x (4 * C ^ 2 * h ^ 2 * a) := by
  have hh : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have key : ∀ i j, |l i * l j| ≤ C * h ^ 2 * a → |x i - l i| ≤ C * h ^ 3 * b →
      |l i * (x j - l j)| ≤ C * h ^ 4 * b → |x i * x j| ≤ 4 * C ^ 2 * h ^ 2 * a := by
    intro i j hij hi hj
    have e : x i * x j = l i * l j + l i * (x j - l j) + (x i - l i) * x j := by ring
    have k2 := prod_le hi (H.x_le hC h0 h1 a0 a1 b0 ba d1 j)
    have C2 : C ≤ C ^ 2 := by nlinarith
    have k3 : C * h ^ 2 * a ≤ C ^ 2 * h ^ 2 * a := by gcongr
    have k4 : C * h ^ 4 * b ≤ C ^ 2 * h ^ 2 * a := by gcongr
    have k5 : C * h ^ 3 * b * (2 * C * h) ≤ 2 * (C ^ 2 * h ^ 2 * a) := by
      calc _ = 2 * (C ^ 2 * h ^ 4 * b) := by ring
        _ ≤ _ := by gcongr
    have s := (abs_add_le (l i * l j + l i * (x j - l j)) ((x i - l i) * x j)).trans
      (add_le_add_left (abs_add_le (l i * l j) (l i * (x j - l j))) _)
    rw [e]
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := H.lc
  exact ⟨key _ _ c1 H.xu0 H.c01, key _ _ c2 H.xu0 H.c03, key _ _ c3 H.xu2 H.c21,
    key _ _ c4 H.xu2 H.c23⟩

include d0 bd

/-- Second variation: the bound of step (3). -/
lemma Pt.T_le {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ x y l : X, small x → small y →
      ∀ p q r k t t' : ℝ, |x 0 - l 0| ≤ p → |x 2 - l 2| ≤ p → |x 1 - l 1| ≤ q → |x 3 - l 3| ≤ q →
      (∀ i, |y i - l i| ≤ r) → (∀ i, |l i| ≤ k) → crossLe x t → crossLe y t →
      |l 0 * (x 1 - l 1)| ≤ t' → |l 0 * (x 3 - l 3)| ≤ t' → |l 2 * (x 1 - l 1)| ≤ t' →
      |l 2 * (x 3 - l 3)| ≤ t' →
      |2 * (area x - area y) + (l 0 * (x 1 - y 1) + l 2 * (x 3 - y 3))
          + (flux y 1 * (x 0 - y 0) + flux y 3 * (x 2 - y 2))|
        ≤ c * (p * (q + r) + t * (t' + p * q + (k + p + r) * (p + r)) + t * (k + r) * (p + r)))
    (sx : small x) (sy : small y) :
    |2 * (area x - area y) + (l 0 * (x 1 - y 1) + l 2 * (x 3 - y 3))
          + (flux y 1 * (x 0 - y 0) + flux y 3 * (x 2 - y 2))|
      ≤ c * (16 * (4 * C ^ 3) ^ 3) * ((h ^ 3 * a) ^ 2 + en (y - l)) := by
  have C2 : C ≤ C ^ 2 := by nlinarith
  have C3 : C ^ 2 ≤ C ^ 3 := by nlinarith [sq_nonneg C]
  have C31 : 1 ≤ C ^ 3 := by linarith
  set E := 4 * C ^ 3 with hE
  have E1 : 1 ≤ E := by linarith
  have CE : C ≤ E := by linarith
  have EE : E ≤ E ^ 2 := by nlinarith
  obtain ⟨r, r0, hre⟩ : ∃ r : ℝ, 0 ≤ r ∧ en (y - l) = r ^ 2 :=
    ⟨√(en (y - l)), Real.sqrt_nonneg _, (Real.sq_sqrt (energy_pos (y - l))).symm⟩
  have hr : ∀ i, |y i - l i| ≤ r := by
    intro i
    refine abs_le_of_sq_le_sq ?_ r0
    rw [← hre]
    unfold en dot
    simp only [Pi.sub_apply]
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (y 0 - l 0), sq_nonneg (y 1 - l 1), sq_nonneg (y 2 - l 2),
        sq_nonneg (y 3 - l 3)]
  have t0 := hT x y l sx sy _ _ _ _ _ _ H.xu0 H.xu2 H.xv1 H.xv3 hr H.ll
    (H.x_cross hC h0 h1 a0 a1 b0 ba d1) (H.y_cross hC h0 h1 a0 a1) H.c01 H.c03 H.c21 H.c23
  refine t0.trans ?_
  rw [mul_assoc c]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [hre]
  clear t0 hT hr hre
  refine err_le E1 (by positivity) (by positivity) r0 (by positivity) ?_ ?_ ?_ ?_ ?_
  · calc C * h ^ 3 * b ≤ E * h ^ 3 * a := by gcongr
      _ = _ := by ring
  · calc C * h ^ 3 * b * (C * h ^ 3 * d) = C ^ 2 * h ^ 6 * (b * d) := by ring
      _ ≤ E ^ 2 * h ^ 6 * a ^ 2 := by gcongr
      _ = _ := by ring
  · have : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    calc 4 * C ^ 2 * h ^ 2 * a ≤ 4 * C ^ 3 * 1 * 1 := by gcongr
      _ = _ := by rw [hE]; ring
  · calc 4 * C ^ 2 * h ^ 2 * a * (C * h) = E * h ^ 3 * a := by rw [hE]; ring
      _ ≤ E ^ 2 * h ^ 3 * a := by gcongr
      _ = _ := by ring
  · calc 4 * C ^ 2 * h ^ 2 * a * (C * h ^ 4 * b) = E * h ^ 6 * a * b := by rw [hE]; ring
      _ ≤ E ^ 2 * h ^ 6 * a * a := by gcongr
      _ = _ := by ring

end

/-- The energy at one point is at most twice the work plus the square of `K`. -/
lemma en_le (y l : X) : en (y - l) ≤ 2 * dot (flux y - l) (y - l) + en (flux y - y) := by
  unfold en dot
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (flux y 0 - l 0), sq_nonneg (flux y 1 - l 1), sq_nonneg (flux y 2 - l 2),
    sq_nonneg (flux y 3 - l 3)]

lemma en_bound {x : X} {M : ℝ} (h : ∀ i, |x i| ≤ M) : en x ≤ 4 * M ^ 2 := by
  have k i := sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
  unfold en dot
  nlinarith [k 0, k 1, k 2, k 3]

end F2
end CleanHRT
