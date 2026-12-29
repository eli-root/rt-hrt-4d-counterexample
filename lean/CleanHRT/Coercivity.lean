import CleanHRT.Euler

/-! The nonlinear flux on the entire small-slope ball. We use -2 times the
area derivative and interchange u and v. All constants are explicit. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT
namespace Slope

def cr (a b c d : ℝ) := a*d - c*b
def G (a b c d : ℝ) := √(1 - (a*b + c*d) - cr a b c d ^ 2 / 4)
def J (a b c d : ℝ) := (a - cr a b c d * c / 2) / G a b c d

/-- One component. The other three follow by interchanging rows or columns. -/
lemma current_J (a b c d z : ℝ) :
    -2 * current (0,1) (a,b) (c,d) z = J a b c d / z^2 ∧
    -2 * current (1,0) (a,b) (c,d) z = J b a d c / z^2 := by
  have e : G b a d c = G a b c d := by unfold G cr; congr 1; ring
  unfold J
  rw [e]
  simp [current, rad, G, cr]
  constructor <;> ring

structure Small (a b c d : ℝ) : Prop where
  ha : |a| ≤ 1/10
  hb : |b| ≤ 1/10
  hc : |c| ≤ 1/10
  hd : |d| ≤ 1/10

variable {a b c d A B C D M : ℝ}
lemma Small.row (x : Small a b c d) : Small b a d c := ⟨x.hb,x.ha,x.hd,x.hc⟩
lemma Small.flip (x : Small a b c d) : Small c d a b := ⟨x.hc,x.hd,x.ha,x.hb⟩

private lemma prod (h : |a| ≤ 1/10) (k : |b| ≤ 1/10) : |a*b| ≤ 1/100 := by
  rw [abs_mul]
  nlinarith [mul_le_mul h k (abs_nonneg b) (by norm_num)]

lemma Small.cross (x : Small a b c d) : |cr a b c d| ≤ 1/50 :=
  (abs_sub _ _).trans (by linarith [prod x.ha x.hd, prod x.hc x.hb])

lemma Small.G_bounds (x : Small a b c d) :
    98/100 ≤ G a b c d ∧ G a b c d ≤ 102/100 ∧
    G a b c d ^ 2 = 1 - (a*b + c*d) - cr a b c d ^ 2 / 4 := by
  have h := sq_le_sq.mpr (x.cross.trans (le_abs_self _))
  have h1 := abs_le.mp (prod x.ha x.hb)
  have h2 := abs_le.mp (prod x.hc x.hd)
  unfold G
  have hp : 0 ≤ 1 - (a*b + c*d) - cr a b c d ^ 2 / 4 := by linarith
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), (Real.sqrt_le_iff).2
    ⟨by norm_num, by linarith [sq_nonneg (cr a b c d)]⟩, Real.sq_sqrt hp⟩

private lemma pair_diff (ha : |a| ≤ 1/10) (hB : |B| ≤ 1/10)
    (ua : |a-A| ≤ M) (ub : |b-B| ≤ M) : |a*b-A*B| ≤ M/5 := by
  rw [show a*b-A*B = a*(b-B)+(a-A)*B by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul ha ub (abs_nonneg _) (by norm_num),
    mul_le_mul ua hB (abs_nonneg _) ((abs_nonneg _).trans ua)]

lemma cross_diff (x : Small a b c d) (y : Small A B C D)
    (ua : |a-A| ≤ M) (ub : |b-B| ≤ M) (uc : |c-C| ≤ M) (ud : |d-D| ≤ M) :
    |cr a b c d - cr A B C D| ≤ 2*M/5 := by
  rw [show cr a b c d - cr A B C D = (a*d-A*D)-(c*b-C*B) by unfold cr; ring]
  exact (abs_sub _ _).trans (by linarith [pair_diff x.ha y.hd ua ud, pair_diff x.hc y.hb uc ub])

lemma G_diff (x : Small a b c d) (y : Small A B C D)
    (ua : |a-A| ≤ M) (ub : |b-B| ≤ M) (uc : |c-C| ≤ M) (ud : |d-D| ≤ M) :
    |G a b c d - G A B C D| ≤ M/4 := by
  have hM := (abs_nonneg _).trans ua
  have e : |cr a b c d ^ 2 - cr A B C D ^ 2| ≤ 2*M/125 := by
    rw [sq_sub_sq, abs_mul]
    have t := (abs_add_le (cr a b c d) (cr A B C D)).trans (add_le_add x.cross y.cross)
    linarith [mul_le_mul t (cross_diff x y ua ub uc ud) (abs_nonneg _) (by norm_num)]
  obtain ⟨x1,-,x2⟩ := x.G_bounds
  obtain ⟨y1,-,y2⟩ := y.G_bounds
  have h : |G a b c d ^ 2 - G A B C D ^ 2| ≤ M*41/100 := by
    rw [x2,y2,abs_le]
    constructor <;> linarith [abs_le.mp (pair_diff x.ha y.hb ua ub),
      abs_le.mp (pair_diff x.hc y.hd uc ud), abs_le.mp e]
  rw [sq_sub_sq, abs_mul, abs_of_pos (show 0 < G a b c d + G A B C D by linarith)] at h
  nlinarith [mul_le_mul_of_nonneg_right (show 196/100 ≤ G a b c d + G A B C D by linarith)
    (abs_nonneg (G a b c d - G A B C D))]

lemma Small.J_bound (x : Small a b c d) : |J a b c d| ≤ 11/100 := by
  have t := x.G_bounds.1
  unfold J
  rw [abs_div, abs_of_pos (show 0 < G a b c d by linarith), div_le_iff₀ (by linarith)]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [x.ha, mul_le_mul x.cross x.hc (abs_nonneg _) (by norm_num)]

lemma J_diff (x : Small a b c d) (y : Small A B C D)
    (ua : |a-A| ≤ M) (ub : |b-B| ≤ M) (uc : |c-C| ≤ M) (ud : |d-D| ≤ M) :
    |J a b c d - J A B C D - (a-A)| ≤ M/10 := by
  obtain ⟨x1,x2,-⟩ := x.G_bounds
  have y1 := y.G_bounds.1
  have hM := (abs_nonneg _).trans ua
  have gx : 0 < G a b c d := by linarith
  have gy : 0 < G A B C D := by linarith
  have e : (J a b c d - J A B C D - (a-A)) * G a b c d =
      (a-A)*(1-G a b c d) - J A B C D*(G a b c d-G A B C D) -
        ((cr a b c d - cr A B C D)*c + cr A B C D*(c-C))/2 := by
    unfold J
    field_simp
    ring
  apply le_of_mul_le_mul_right _ gx
  rw [show |J a b c d - J A B C D - (a-A)| * G a b c d = |(J a b c d - J A B C D - (a-A))*G a b c d| by rw [abs_mul, abs_of_pos gx], e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t := abs_add_le ((cr a b c d - cr A B C D)*c) (cr A B C D*(c-C))
  simp only [abs_mul] at t ⊢
  have u : |1-G a b c d| ≤ 1/50 := abs_le.mpr (by constructor <;> linarith)
  linarith [mul_le_mul ua u (abs_nonneg _) hM,
    mul_le_mul y.J_bound (G_diff x y ua ub uc ud) (abs_nonneg _) (by norm_num),
    mul_le_mul (cross_diff x y ua ub uc ud) x.hc (abs_nonneg _) (by positivity),
    mul_le_mul y.cross uc (abs_nonneg _) (by norm_num), mul_le_mul_of_nonneg_left x1 hM]

/-- Area after removing its linear part at the reference slope. -/
def remainder (a b c d A B C D : ℝ) :=
  2*(G a b c d-G A B C D) + J B A D C*(a-A) + J A B C D*(b-B) +
    J D C B A*(c-C) + J C D A B*(d-D)

lemma G_swap (a b c d : ℝ) : G b a d c = G a b c d := by unfold G cr; congr 1; ring
lemma G_flip (a b c d : ℝ) : G c d a b = G a b c d := by unfold G cr; congr 1; ring

lemma remainder_id (x : Small a b c d) (y : Small A B C D) :
    remainder a b c d A B C D * G A B C D =
      -((a-A)*(b-B) + (c-C)*(d-D)) - (cr a b c d - cr A B C D)^2/4 -
      cr A B C D * ((a-A)*(d-D)-(c-C)*(b-B))/2 - (G a b c d - G A B C D)^2 := by
  have hy : G A B C D ≠ 0 := by linarith [y.G_bounds.1]
  have k := x.G_bounds.2.2
  have l := y.G_bounds.2.2
  unfold remainder J
  rw [G_swap A B C D, G_swap C D A B, G_flip A B C D]
  simp only [add_mul, mul_assoc, mul_comm (d-D) (G A B C D), mul_comm (b-B) (G A B C D),
    mul_comm (c-C) (G A B C D), mul_comm (a-A) (G A B C D)]
  simp only [← mul_assoc, div_mul_cancel₀ _ hy]
  unfold cr at *
  linear_combination k - l

private lemma prod_err (ua : |a| ≤ M) (ub : |b| ≤ M) : |a*b| ≤ M^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ua ub (abs_nonneg _) ((abs_nonneg _).trans ua)

lemma remainder_bound (x : Small a b c d) (y : Small A B C D)
    (ua : |a-A| ≤ M) (ub : |b-B| ≤ M) (uc : |c-C| ≤ M) (ud : |d-D| ≤ M) :
    |remainder a b c d A B C D| ≤ 3*M^2 := by
  have gy : 0 < G A B C D := by linarith [y.G_bounds.1]
  have he := (abs_add_le _ _).trans (add_le_add (prod_err ua ub) (prod_err uc ud))
  have ht := (abs_sub _ _).trans (add_le_add (prod_err ua ud) (prod_err uc ub))
  have hx : |cr A B C D * ((a-A)*(d-D)-(c-C)*(b-B))| ≤ 1/50*(M^2+M^2) := by
    rw [abs_mul]; exact mul_le_mul y.cross ht (abs_nonneg _) (by norm_num)
  have u := sq_le_sq.mpr ((cross_diff x y ua ub uc ud).trans (le_abs_self _))
  have v := sq_le_sq.mpr ((G_diff x y ua ub uc ud).trans (le_abs_self _))
  apply le_of_mul_le_mul_right _ gy
  rw [show |remainder a b c d A B C D| * G A B C D =
      |remainder a b c d A B C D * G A B C D| by rw [abs_mul, abs_of_pos gy], remainder_id x y]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he, abs_le.mp hx, sq_nonneg (cr a b c d - cr A B C D),
    sq_nonneg (G a b c d - G A B C D), mul_le_mul_of_nonneg_left y.G_bounds.1 (sq_nonneg M),
    sq_nonneg M]

/-- Pairing against the error in derivatives. -/
def pairing (a b c d A B C D : ℝ) :=
  (J a b c d-J A B C D)*(a-A) + (J b a d c-J B A D C)*(b-B) +
  (J c d a b-J C D A B)*(c-C) + (J d c b a-J D C B A)*(d-D)

private lemma one_lower (x : Small a b c d) (y : Small A B C D)
    (ua : |a-A| ≤ M) (ub : |b-B| ≤ M) (uc : |c-C| ≤ M) (ud : |d-D| ≤ M) :
    (a-A)^2 - M/10 * |a-A| ≤ (J a b c d-J A B C D)*(a-A) := by
  have H := mul_le_mul_of_nonneg_right (J_diff x y ua ub uc ud) (abs_nonneg (a-A))
  rw [← abs_mul, abs_le] at H
  linarith

lemma l1_sq (x y z t : ℝ) :
    (|x| + |y| + |z| + |t|)^2 ≤ 4*(x^2 + y^2 + z^2 + t^2) := by
  nlinarith [sq_abs x,sq_abs y,sq_abs z,sq_abs t,sq_nonneg (|x|-|y|),sq_nonneg (|x|-|z|),
    sq_nonneg (|x|-|t|),sq_nonneg (|y|-|z|),sq_nonneg (|y|-|t|),sq_nonneg (|z|-|t|)]

/-- Simultaneous coercivity and quadratic control, with identical smallness hypotheses. -/
theorem energy_area (x : Small a b c d) (y : Small A B C D) :
    3/5*((a-A)^2 + (b-B)^2 + (c-C)^2 + (d-D)^2) ≤ pairing a b c d A B C D ∧
    |remainder a b c d A B C D| ≤ 12*((a-A)^2 + (b-B)^2 + (c-C)^2 + (d-D)^2) := by
  let N := |a-A| + |b-B| + |c-C| + |d-D|
  have h : |a-A| ≤ N ∧ |b-B| ≤ N ∧ |c-C| ≤ N ∧ |d-D| ≤ N := by
    dsimp [N]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [abs_nonneg (a-A), abs_nonneg (b-B),
      abs_nonneg (c-C), abs_nonneg (d-D)]
  obtain ⟨ua,ub,uc,ud⟩ := h
  have hn := l1_sq (a-A) (b-B) (c-C) (d-D)
  constructor
  · unfold pairing
    have p := one_lower x y ua ub uc ud
    have q := one_lower x.row y.row ub ua ud uc
    have r := one_lower x.flip y.flip uc ud ua ub
    have s := one_lower x.flip.row y.flip.row ud uc ub ua
    dsimp [N] at p q r s
    linarith only [hn,p,q,r,s]
  · have t := remainder_bound x y ua ub uc ud
    dsimp [N] at t
    linarith only [hn,t]

end Slope
end CleanHRT
