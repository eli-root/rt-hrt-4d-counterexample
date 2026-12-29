import CleanSecond.Iface

/-! Piece B1: algebra of the slopes. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT
namespace AlgAux
open Slope

lemma mul_le' {a b A B : ℝ} (h : |a| ≤ A) (k : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

/-- `G - 1` and `J - a` are small with the products. -/
lemma G_one {a b c d t : ℝ} (x : Small a b c d) (h1 : |a*b| ≤ t) (h2 : |a*d| ≤ t)
    (h3 : |c*b| ≤ t) (h4 : |c*d| ≤ t) : |cr a b c d| ≤ 2*t ∧ |1 - G a b c d| ≤ 11/10*t := by
  have hc : |cr a b c d| ≤ 2*t := (abs_sub _ _).trans (by linarith)
  refine ⟨hc, ?_⟩
  obtain ⟨g1, -, g3⟩ := x.G_bounds
  have hs : cr a b c d ^ 2 ≤ t/25 := by
    have := mul_le' x.cross hc
    rw [← sq, abs_of_nonneg (sq_nonneg _)] at this
    linarith
  have h0 := sq_nonneg (cr a b c d)
  have e : (1 - G a b c d) * (1 + G a b c d) = (a*b+c*d) + cr a b c d ^ 2 / 4 := by
    linear_combination -g3
  have ha : |(1 - G a b c d) * (1 + G a b c d)| ≤ 2*t + t/100 := by
    rw [e]
    have := abs_le.mp h1
    have := abs_le.mp h4
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (show 0 < 1 + G a b c d by linarith)] at ha
  nlinarith [mul_le_mul_of_nonneg_left (show 198/100 ≤ 1 + G a b c d by linarith)
    (abs_nonneg (1 - G a b c d)), (abs_nonneg _).trans h1]

lemma J_one {a b c d t k : ℝ} (x : Small a b c d) (h1 : |a*b| ≤ t) (h2 : |a*d| ≤ t)
    (h3 : |c*b| ≤ t) (h4 : |c*d| ≤ t) (ha : |a| ≤ k) (hc : |c| ≤ k) :
    |J a b c d - a| ≤ 3*t*k := by
  obtain ⟨c1, g⟩ := G_one x h1 h2 h3 h4
  have g1 := x.G_bounds.1
  have gp : 0 < G a b c d := by linarith
  have e : (J a b c d - a) * G a b c d = a * (1 - G a b c d) - cr a b c d * c / 2 := by
    unfold J; field_simp; ring
  have t0 := (abs_nonneg _).trans h1
  have k0 := (abs_nonneg _).trans ha
  have b1 := mul_le' ha g
  have b2 := mul_le' c1 hc
  have bb : |(J a b c d - a) * G a b c d| ≤ 21/10*(t*k) := by
    rw [e]
    have := abs_le.mp b1
    have := abs_le.mp b2
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos gp] at bb
  have := mul_le_mul_of_nonneg_left g1 (abs_nonneg (J a b c d - a))
  linarith [mul_nonneg t0 k0]

end AlgAux
open AlgAux

theorem algK : AlgK := by
  refine ⟨3, by norm_num, fun x hx t k ⟨h1, h2, h3, h4⟩ hk i => ?_⟩
  have c1 : ∀ a b : ℝ, |a*b| ≤ t → |b*a| ≤ t := fun a b h => by rwa [mul_comm]
  fin_cases i
  · exact J_one hx h1 h2 h3 h4 (hk 0) (hk 2)
  · exact J_one hx.row (c1 _ _ h1) (c1 _ _ h3) (c1 _ _ h2) (c1 _ _ h4) (hk 1) (hk 3)
  · exact J_one hx.flip h4 h3 h2 h1 (hk 2) (hk 0)
  · exact J_one hx.flip.row (c1 _ _ h4) (c1 _ _ h2) (c1 _ _ h3) (c1 _ _ h1) (hk 3) (hk 1)

namespace AlgAux
open Slope

/-- The even part of the area: `2G + m` varies with an extra factor `t`. -/
lemma q_diff {a b c d A B C D t M : ℝ} (x : Small a b c d) (y : Small A B C D)
    (x1 : |a*b| ≤ t) (x2 : |a*d| ≤ t) (x3 : |c*b| ≤ t) (x4 : |c*d| ≤ t)
    (y1 : |A*B| ≤ t) (y2 : |A*D| ≤ t) (y3 : |C*B| ≤ t) (y4 : |C*D| ≤ t)
    (hm : |(a*b+c*d) - (A*B+C*D)| ≤ M) (hc : |cr a b c d - cr A B C D| ≤ M) :
    |2*(G a b c d - G A B C D) + ((a*b+c*d) - (A*B+C*D))| ≤ 3*t*M := by
  obtain ⟨cx, gx⟩ := G_one x x1 x2 x3 x4
  obtain ⟨cy, gy⟩ := G_one y y1 y2 y3 y4
  obtain ⟨u1, -, u3⟩ := x.G_bounds
  obtain ⟨v1, -, v3⟩ := y.G_bounds
  have t0 := (abs_nonneg _).trans x1
  have M0 := (abs_nonneg _).trans hm
  set S := G a b c d + G A B C D with hS
  have hS1 : 196/100 ≤ S := by linarith
  have e : (2*(G a b c d - G A B C D) + ((a*b+c*d) - (A*B+C*D))) * S =
      ((a*b+c*d) - (A*B+C*D)) * (S - 2) -
        (cr a b c d - cr A B C D) * (cr a b c d + cr A B C D) / 2 := by
    rw [hS]; linear_combination 2*u3 - 2*v3
  have b1 : |S - 2| ≤ 22/10*t := by
    have := abs_le.mp gx
    have := abs_le.mp gy
    rw [abs_le]; constructor <;> linarith
  have b2 : |cr a b c d + cr A B C D| ≤ 4*t := (abs_add_le _ _).trans (by linarith)
  have b3 := mul_le' hm b1
  have b4 := mul_le' hc b2
  have bb : |(2*(G a b c d - G A B C D) + ((a*b+c*d) - (A*B+C*D))) * S| ≤ 42/10*(t*M) := by
    rw [e]
    have := abs_le.mp b3
    have := abs_le.mp b4
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (show 0 < S by linarith)] at bb
  have := mul_le_mul_of_nonneg_left hS1
    (abs_nonneg (2*(G a b c d - G A B C D) + ((a*b+c*d) - (A*B+C*D))))
  linarith [mul_nonneg t0 M0]

/-- One product `u`-slope times change of `v`-slope, plus change of `u`-slope times `v`-slope. -/
lemma prod_diff {a b A B la lb p q r k t' : ℝ} (ha : |a-la| ≤ p) (hb : |b-lb| ≤ q)
    (hA : |A-la| ≤ r) (hB : |B-lb| ≤ r) (ka : |la| ≤ k) (kb : |lb| ≤ k)
    (ht : |la*(b-lb)| ≤ t') : |a*b-A*B| ≤ t' + p*q + 2*((k+p+r)*(p+r)) := by
  have p0 := (abs_nonneg _).trans ha
  have r0 := (abs_nonneg _).trans hA
  have k0 := (abs_nonneg _).trans ka
  have e : a*b-A*B = la*(b-lb) + (a-la)*(b-lb) - la*(B-lb) - (a-la)*(B-lb)
      + ((a-la) - (A-la))*(lb + (B-lb)) := by ring
  have h1 := abs_le.mp (mul_le' ha hb)
  have h2 := abs_le.mp (mul_le' ka hB)
  have h3 := abs_le.mp (mul_le' ha hB)
  have h4 := abs_le.mp (mul_le' ((abs_sub _ _).trans (add_le_add ha hA))
    ((abs_add_le _ _).trans (add_le_add kb hB)))
  have h5 := abs_le.mp ht
  rw [e]
  have n1 := mul_nonneg k0 p0
  have n2 := mul_nonneg p0 p0
  have n3 := mul_nonneg p0 r0
  have n4 := mul_nonneg r0 r0
  have n5 := mul_nonneg k0 r0
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, h3, h4, h5, n1, n2, n3, n4, n5]

lemma sum2 {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a+b| ≤ 2*M :=
  (abs_add_le _ _).trans (by linarith)

end AlgAux

theorem algT : AlgT := by
  refine ⟨12, by norm_num, fun x y l hx hy p q r k t t' h0 h2 h1 h3 hy' hl
    ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩ t1 t2 t3 t4 => ?_⟩
  have p0 := (abs_nonneg _).trans h0
  have q0 := (abs_nonneg _).trans h1
  have r0 := (abs_nonneg _).trans (hy' 0)
  have k0 := (abs_nonneg _).trans (hl 0)
  have tt0 := (abs_nonneg _).trans x1
  have t'0 := (abs_nonneg _).trans t1
  have c1 : ∀ a b : ℝ, |a*b| ≤ t → |b*a| ≤ t := fun a b h => by rwa [mul_comm]
  have yk : ∀ i, |y i| ≤ k + r := fun i => by
    have := (abs_add_le (l i) (y i - l i)).trans (add_le_add (hl i) (hy' i))
    rwa [add_sub_cancel] at this
  set N := t' + p*q + 2*((k+p+r)*(p+r)) with hN
  have d01 := prod_diff h0 h1 (hy' 0) (hy' 1) (hl 0) (hl 1) t1
  have d03 := prod_diff h0 h3 (hy' 0) (hy' 3) (hl 0) (hl 3) t2
  have d21 := prod_diff h2 h1 (hy' 2) (hy' 1) (hl 2) (hl 1) t3
  have d23 := prod_diff h2 h3 (hy' 2) (hy' 3) (hl 2) (hl 3) t4
  have hm : |(x 0*x 1+x 2*x 3) - (y 0*y 1+y 2*y 3)| ≤ 2*N := by
    rw [show (x 0*x 1+x 2*x 3) - (y 0*y 1+y 2*y 3) = (x 0*x 1-y 0*y 1)+(x 2*x 3-y 2*y 3) by ring]
    exact sum2 d01 d23
  have hc : |Slope.cr (x 0) (x 1) (x 2) (x 3) - Slope.cr (y 0) (y 1) (y 2) (y 3)| ≤ 2*N := by
    rw [show Slope.cr (x 0) (x 1) (x 2) (x 3) - Slope.cr (y 0) (y 1) (y 2) (y 3)
      = (x 0*x 3-y 0*y 3)+-(x 2*x 1-y 2*y 1) by unfold Slope.cr; ring]
    exact sum2 d03 (by rwa [abs_neg])
  have Q := q_diff hx hy x1 x2 x3 x4 y1 y2 y3 y4 hm hc
  have K1 : |Slope.flux y 1 - y 1| ≤ 3*t*(k+r) :=
    J_one hy.row (c1 _ _ y1) (c1 _ _ y3) (c1 _ _ y2) (c1 _ _ y4) (yk 1) (yk 3)
  have K3 : |Slope.flux y 3 - y 3| ≤ 3*t*(k+r) :=
    J_one hy.flip.row (c1 _ _ y4) (c1 _ _ y2) (c1 _ _ y3) (c1 _ _ y1) (yk 3) (yk 1)
  have s0 : ∀ i b, |x i - l i| ≤ b → |x i - y i| ≤ b + r := fun i b h => by
    rw [show x i - y i = (x i - l i) - (y i - l i) by ring]
    exact (abs_sub _ _).trans (add_le_add h (hy' i))
  have T1 := sum2 (mul_le' h0 (s0 1 q h1)) (mul_le' h2 (s0 3 q h3))
  have T3 := sum2 (mul_le' K1 (s0 0 p h0)) (mul_le' K3 (s0 2 p h2))
  have e : 2 * (Slope.area x - Slope.area y) + (l 0 * (x 1 - y 1) + l 2 * (x 3 - y 3))
      + (Slope.flux y 1 * (x 0 - y 0) + Slope.flux y 3 * (x 2 - y 2)) =
      -((x 0-l 0)*(x 1-y 1)+(x 2-l 2)*(x 3-y 3))
      + (2*(Slope.G (x 0) (x 1) (x 2) (x 3) - Slope.G (y 0) (y 1) (y 2) (y 3))
          + ((x 0*x 1+x 2*x 3) - (y 0*y 1+y 2*y 3)))
      + ((Slope.flux y 1 - y 1)*(x 0-y 0)+(Slope.flux y 3 - y 3)*(x 2-y 2)) := by
    unfold Slope.area; ring
  rw [e]
  have u1 := abs_le.mp T1
  have u2 := abs_le.mp Q
  have u3 := abs_le.mp T3
  have n1 : 0 ≤ p*(q+r) := by positivity
  have n2 : 0 ≤ t*t' := by positivity
  have n3 : 0 ≤ t*(p*q) := by positivity
  have n4 : 0 ≤ t*((k+p+r)*(p+r)) := by positivity
  have n5 : 0 ≤ t*(k+r)*(p+r) := by positivity
  have fin : 2*(p*(q+r)) + 3*t*(2*N) + 2*(3*t*(k+r)*(p+r)) ≤
      12 * (p*(q+r) + t*(t'+p*q+(k+p+r)*(p+r)) + t*(k+r)*(p+r)) := by
    rw [hN]
    linarith only [n1, n2, n3, n4, n5]
  refine le_trans ?_ fin
  rw [abs_le]
  constructor <;> linarith only [u1, u2, u3]

end CleanHRT
#print axioms CleanHRT.algK
#print axioms CleanHRT.algT
