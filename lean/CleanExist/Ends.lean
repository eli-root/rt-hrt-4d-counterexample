import CleanExist.EndsValue
import CleanExist.EndsGrad

/-! # Piece B: decay at the ends, value and gradient -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Components of the graph, of the edge data, and of the difference with the reference. -/
def ff (f : Plane → ℝ × ℝ) (i : Fin 2) : Plane → ℝ := if i = 0 then fu f else fv f
def ee (e : ℝ → ℝ × ℝ) (i : Fin 2) (y : ℝ) : ℝ := if i = 0 then (e y).1 else (e y).2
def ww (e : ℝ → ℝ × ℝ) (f : Plane → ℝ × ℝ) (i : Fin 2) : Plane → ℝ :=
  fun s => ff f i s + (-1) * cext (ee e i) s

variable {K R L : ℝ} {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ}

lemma SmallSol.comp (h : SmallSol K e f) (i : Fin 2) :
    ContDiffOn ℝ 2 (ff f i) upper ∧ (∀ s ∈ upper, graphOp f (ff f i) s = 0) ∧
    (∀ s ∈ upper, ∀ a, |pd a (ff f i) s| ≤ K) ∧
    (∀ s ∈ upper, |pd 1 (ff f i) s| ≤ K * (s.2 / (1 + s.2))) ∧
    (∀ s ∈ upper, ∀ a b, |pd a (pd b (ff f i)) s| ≤ K / (1 + s.2)) ∧
    (∀ s ∈ upper, |ff f i s - ee e i s.1| ≤ K * s.2) := by
  by_cases hi : i = 0
  · subst hi
    exact ⟨h.cd_fu, fun s hs => (h.eq s hs).1, fun s hs a => (h.d1 s hs a).1,
      fun s hs => (h.dz s hs).1, fun s hs a b => (h.d2 s hs a b).1,
      fun s hs => (norm_fst_le _).trans (h.trace s hs)⟩
  · have e1 : ff f i = fv f := by simp [ff, hi]
    have e2 : ee e i = fun y => (e y).2 := by ext; simp [ee, hi]
    rw [e1, e2]
    exact ⟨h.cd_fv, fun s hs => (h.eq s hs).2, fun s hs a => (h.d1 s hs a).2,
      fun s hs => (h.dz s hs).2, fun s hs a b => (h.d2 s hs a b).2,
      fun s hs => (norm_snd_le _).trans (h.trace s hs)⟩

lemma SmallSol.qq_le' (h : SmallSol K e f) (hK : K ≤ 1 / 100) (s : Plane) (hs : s ∈ upper)
    (a b : Fin 2) : |qq f a b s| ≤ 1 / 1000 := by
  have h0 := h.K_nonneg
  obtain ⟨a1, a2⟩ := h.d1 s hs a
  obtain ⟨b1, b2⟩ := h.d1 s hs b
  have m : ∀ x y : ℝ, |x| ≤ K → |y| ≤ K → |x * y| ≤ 1 / 1000 := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have c1 := abs_le.1 (m _ _ a1 b2)
  have c2 := abs_le.1 (m _ _ a2 b1)
  unfold qq
  rw [abs_le]; constructor <;> linarith

lemma ww_pd (h : SmallSol K e f) (hc : ∀ i, CompData R L (ee e i)) {s : Plane} (hs : s ∈ upper)
    (i a : Fin 2) : pd a (ww e f i) s = pd a (ff f i) s - pd a (cext (ee e i)) s := by
  have h1 := (h.comp i).1.contDiffAt (isOpen_upper.mem_nhds hs)
  have h2 : ContDiffAt ℝ 2 (cext (ee e i)) s := (hc i).cd.contDiffAt
  unfold ww
  rw [ends_pd_add (cd2_diff h1) (cd2_diff (contDiffAt_const.mul h2)), ends_pd_smul (cd2_diff h2)]
  ring

lemma ww_pd_pd (h : SmallSol K e f) (hc : ∀ i, CompData R L (ee e i)) {s : Plane} (hs : s ∈ upper)
    (i a b : Fin 2) : pd a (pd b (ww e f i)) s
      = pd a (pd b (ff f i)) s - pd a (pd b (cext (ee e i))) s := by
  have h1 := (h.comp i).1.contDiffAt (isOpen_upper.mem_nhds hs)
  have h2 : ContDiffAt ℝ 2 (cext (ee e i)) s := (hc i).cd.contDiffAt
  unfold ww
  rw [ends_pd_pd_add h1 (contDiffAt_const.mul h2), ends_pd_pd_smul h2]
  ring

lemma ww_cd (h : SmallSol K e f) (hc : ∀ i, CompData R L (ee e i)) {s : Plane} (hs : s ∈ upper)
    (i : Fin 2) : ContDiffAt ℝ 2 (ww e f i) s :=
  ((h.comp i).1.contDiffAt (isOpen_upper.mem_nhds hs)).add
    (contDiffAt_const.mul (hc i).cd.contDiffAt)

lemma CompData.e_le {c : ℝ → ℝ} (h : CompData R L c) {s : Plane} (hs : s ∈ upper) (a : Fin 2) :
    |pd a (cext c) s| ≤ DR R * L * endR s * (1 + s.2) := by
  have hz : 0 < s.2 := hs
  have h0 : 0 ≤ DR R * L * endR s :=
    mul_nonneg (mul_nonneg (DR_pos R).le h.L_nonneg) (rr_pos s).le
  have := mul_nonneg h0 hz.le
  fin_cases a
  · have := h.e0 (s := s); simp only [Fin.zero_eta]; linarith
  · have := h.e1 hs; simp only [Fin.mk_one]; linarith

/-- The Laplacian of the difference in terms of a weighted gradient bound. -/
lemma lap_bound (h : SmallSol K e f) (hK : K ≤ 1 / 100) (hc : ∀ i, CompData R L (ee e i))
    {N X : ℝ} {s : Plane} (hs : s ∈ upper)
    (H1 : ∀ i, |pd 1 (ww e f i) s| ≤ N * (s.2 * X))
    (H2 : ∀ i a, K * |pd a (ww e f i) s| ≤ N * X * (1 + s.2)) (i : Fin 2) :
    |pd 0 (pd 0 (ww e f i)) s + pd 1 (pd 1 (ww e f i)) s|
      ≤ 11 / 5 * (N * X) + 5 * (DR R * L * endR s) := by
  have hz : 0 < s.2 := hs
  have hz1 : 0 < 1 + s.2 := by linarith
  have hK0 := h.K_nonneg
  have hP0 : 0 ≤ DR R * L * endR s :=
    mul_nonneg (mul_nonneg (DR_pos R).le (hc 0).L_nonneg) (rr_pos s).le
  have hNX : 0 ≤ N * X := by
    have := (mul_nonneg hK0 (abs_nonneg _)).trans (H2 0 0)
    exact nonneg_of_mul_nonneg_left this hz1
  -- first derivatives of the graph
  have g1 : ∀ j a, K * |pd a (ff f j) s| ≤ (N * X + DR R * L * endR s) * (1 + s.2) := by
    intro j a
    have e1 : pd a (ff f j) s = pd a (ww e f j) s + pd a (cext (ee e j)) s := by
      rw [ww_pd h hc hs]; ring
    have e2 := mul_le_mul_of_nonneg_left (abs_add_le (pd a (ww e f j) s) (pd a (cext (ee e j)) s)) hK0
    have e3 := (hc j).e_le hs a
    have e4 : K * |pd a (cext (ee e j)) s| ≤ DR R * L * endR s * (1 + s.2) := by
      have := abs_nonneg (pd a (cext (ee e j)) s)
      nlinarith
    rw [e1]; linarith [H2 j a]
  have g2 : ∀ a b, |qq f a b s| ≤ (N * X + DR R * L * endR s) * (1 + s.2) := by
    intro a b
    have m : ∀ x y : ℝ, |y| ≤ K → K * |x| ≤ (N * X + DR R * L * endR s) * (1 + s.2) →
        |x * y| ≤ (N * X + DR R * L * endR s) * (1 + s.2) := fun x y hy hx => by
      rw [abs_mul]; nlinarith [abs_nonneg x]
    have c1 := abs_le.1 (m _ _ ((h.comp 1).2.2.1 s hs b) (g1 0 a))
    have c2 := abs_le.1 (m _ _ ((h.comp 0).2.2.1 s hs b) (g1 1 a))
    simp only [ff, ite_true, one_ne_zero, ite_false] at c1 c2
    unfold qq
    rw [abs_le]; constructor <;> linarith
  obtain ⟨-, eqn, -, -, hd2, -⟩ := h.comp i
  have g3 : ∀ a b a' b', |qq f a b s * pd a' (pd b' (ff f i)) s|
      ≤ 1 / 100 * (N * X + DR R * L * endR s) := by
    intro a b a' b'
    rw [abs_mul]
    calc _ ≤ (N * X + DR R * L * endR s) * (1 + s.2) * (K / (1 + s.2)) :=
          mul_le_mul (g2 a b) (hd2 s hs a' b') (abs_nonneg _) (by positivity)
      _ = K * (N * X + DR R * L * endR s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have g4 : |pd 1 (ff f i) s / s.2| ≤ N * X + DR R * L * endR s := by
    have e1 : pd 1 (ff f i) s = pd 1 (ww e f i) s + pd 1 (cext (ee e i)) s := by
      rw [ww_pd h hc hs]; ring
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, e1]
    have := abs_add_le (pd 1 (ww e f i) s) (pd 1 (cext (ee e i)) s)
    linarith [H1 i, (hc i).e1 hs]
  have hq := h.qq_le hK s hs
  have hd := det_bounds (hq 0 0) (hq 1 1) (hq 0 1)
  have g5 : |((1 + qq f 0 0 s) * (1 + qq f 1 1 s) - qq f 0 1 s ^ 2 - 1) * (pd 1 (ff f i) s / s.2)|
      ≤ 3 / 100 * (N * X + DR R * L * endR s) := by
    rw [abs_mul]; exact mul_le_mul hd g4 (abs_nonneg _) (by norm_num)
  have E := eqn s hs
  unfold graphOp at E
  rw [ww_pd_pd h hc hs, ww_pd_pd h hc hs]
  have t1 := abs_le.1 (g3 1 1 0 0)
  have t2 := abs_le.1 (g3 0 1 0 1)
  have t3 := abs_le.1 (g3 0 0 1 1)
  have t4 := abs_le.1 g4
  have t5 := abs_le.1 g5
  have t6 := abs_le.1 ((hc i).e00 (s := s))
  have t7 := abs_le.1 ((hc i).e11 (s := s))
  rw [abs_le]; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

/-- One step of the absorption. -/
lemma grad_step (h : SmallSol K e f) (hK : K ≤ 1 / 100) (hc : ∀ i, CompData R L (ee e i))
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε)
    (H1 : ∀ i, ∀ s ∈ upper, |pd 1 (ww e f i) s| ≤ N * (s.2 * (endR s + ε)))
    (H2 : ∀ i a, ∀ s ∈ upper, K * |pd a (ww e f i) s| ≤ N * (endR s + ε) * (1 + s.2)) :
    ∀ i a, ∀ s ∈ upper, |pd a (ww e f i) s|
      ≤ (1200 * (DR R * L) + 2 / 5 * N) * (s.2 * (endR s + ε)) := by
  intro i a s hs
  have hz : 0 < s.2 := hs
  have hr := rr_pos s
  have hP0 : 0 ≤ DR R * L := mul_nonneg (DR_pos R).le (hc 0).L_nonneg
  have hsq : ∀ x : Plane, |x.2 - s.2| ≤ s.2 / 8 → x ∈ upper := fun x hx => by
    have := (abs_le.1 hx).1
    show 0 < x.2
    linarith
  have hval := value_bound (h.qq_le' hK) (h.comp i).1 (h.comp i).2.1 (h.comp i).2.2.2.2.2 (hc i)
  have key := grad_bound (φ := ww e f i) (s := s) (d := s.2 / 8)
    (A := 70 * (DR R * L) * (s.2 ^ 2 * endR s))
    (B := 5 * (N * (endR s + ε)) + 12 * (DR R * L * endR s)) (by positivity)
    (fun x _ h2 => ww_cd h hc (hsq x h2) i)
    (fun x h1 h2 => by
      have hx := hsq x h2
      have hx0 : 0 < x.2 := hx
      have c1 := rr_compare hz h1 h2
      have c2 : x.2 ^ 2 ≤ 81 / 64 * s.2 ^ 2 := by
        have := (abs_le.1 h2).2
        nlinarith
      have c3 : x.2 ^ 2 * endR x ≤ 81 / 64 * s.2 ^ 2 * (9 / 4 * endR s) :=
        mul_le_mul c2 c1 (rr_pos x).le (by positivity)
      have c4 := hval x hx
      rw [endWeight_eq] at c4
      have c5 : ww e f i x = ff f i x - cext (ee e i) x := by unfold ww; ring
      rw [c5]
      have c6 := mul_le_mul_of_nonneg_left c3 hP0
      have c7 : 0 ≤ DR R * L * (s.2 ^ 2 * endR s) := by positivity
      linarith)
    (fun x h1 h2 => by
      have hx := hsq x h2
      have c1 := rr_compare hz h1 h2
      have c2 := lap_bound h hK hc hx (fun j => H1 j x hx) (fun j b => H2 j b x hx) i
      have c3 : N * (endR x + ε) ≤ N * (9 / 4 * (endR s + ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) hN
      have c4 := mul_le_mul_of_nonneg_left c1 hP0
      have c5 : 0 ≤ N * (endR s + ε) := by positivity
      have c6 : 0 ≤ DR R * L * endR s := by positivity
      linarith) a
  have e1 : 2 * (70 * (DR R * L) * (s.2 ^ 2 * endR s)) / (s.2 / 8)
      = 1120 * (DR R * L) * (s.2 * endR s) := by field_simp; ring
  rw [e1] at key
  have p1 : 0 ≤ N * (s.2 * (endR s + ε)) := by positivity
  have p2 : 0 ≤ DR R * L * (s.2 * endR s) := by positivity
  have p3 : 0 ≤ DR R * L * (s.2 * ε) := by positivity
  linarith

/-- **Gradient bound.** -/
theorem gradient_bound (h : SmallSol K e f) (hK : K ≤ 1 / 100) (hc : ∀ i, CompData R L (ee e i)) :
    ∀ i a, ∀ s ∈ upper, |pd a (ww e f i) s| ≤ 2000 * (DR R * L) * (s.2 * endR s) := by
  have hK0 := h.K_nonneg
  have hP0 : 0 ≤ DR R * L := mul_nonneg (DR_pos R).le (hc 0).L_nonneg
  have main : ∀ ε > 0, ∀ i a, ∀ s ∈ upper,
      |pd a (ww e f i) s| ≤ 2000 * (DR R * L) * (s.2 * (endR s + ε)) := by
    intro ε hε
    set N₀ := (K + DR R * L) / ε with hN₀
    have hN₀0 : 0 ≤ N₀ := by positivity
    have hN₀ε : N₀ * ε = K + DR R * L := by rw [hN₀]; field_simp
    have bd : ∀ i a, ∀ s ∈ upper, |pd a (ww e f i) s| ≤ |pd a (ff f i) s| + |pd a (cext (ee e i)) s| :=
      fun i a s hs => by rw [ww_pd h hc hs]; exact abs_sub _ _
    have start1 : ∀ i, ∀ s ∈ upper, |pd 1 (ww e f i) s| ≤ N₀ * (s.2 * (endR s + ε)) := by
      intro i s hs
      have hz : 0 < s.2 := hs
      have b1 := bd i 1 s hs
      have b2 := (h.comp i).2.2.2.1 s hs
      have b3 := (hc i).e1 hs
      have b4 : s.2 / (1 + s.2) ≤ s.2 := div_le_self hz.le (by linarith)
      have b5 := mul_le_mul_of_nonneg_left b4 hK0
      have b6 : DR R * L * (s.2 * endR s) ≤ DR R * L * (s.2 * 1) := by
        have := rr_le_one s; gcongr
      have b7 : N₀ * (s.2 * (endR s + ε)) = N₀ * (s.2 * endR s) + (N₀ * ε) * s.2 := by ring
      have b8 : 0 ≤ N₀ * (s.2 * endR s) := by have := rr_pos s; positivity
      rw [b7, hN₀ε]; linarith
    have start2 : ∀ i a, ∀ s ∈ upper, K * |pd a (ww e f i) s| ≤ N₀ * (endR s + ε) * (1 + s.2) := by
      intro i a s hs
      have hz : 0 < s.2 := hs
      have b1 := bd i a s hs
      have b2 := (h.comp i).2.2.1 s hs a
      have b3 := (hc i).e_le hs a
      have b6 : DR R * L * endR s * (1 + s.2) ≤ DR R * L * 1 * (1 + s.2) := by
        have := rr_le_one s; gcongr
      have b7 : N₀ * (endR s + ε) * (1 + s.2) = N₀ * endR s * (1 + s.2) + (N₀ * ε) * (1 + s.2) := by ring
      have b8 : 0 ≤ N₀ * endR s * (1 + s.2) := by have := rr_pos s; positivity
      have b9 : K * |pd a (ww e f i) s| ≤ 1 * |pd a (ww e f i) s| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have b10 : 0 ≤ K * s.2 := by positivity
      rw [b7, hN₀ε]; linarith
    have iter : ∀ n : ℕ,
        (∀ i, ∀ s ∈ upper, |pd 1 (ww e f i) s|
          ≤ (2000 * (DR R * L) + (2 / 5) ^ n * N₀) * (s.2 * (endR s + ε))) ∧
        (∀ i a, ∀ s ∈ upper, K * |pd a (ww e f i) s|
          ≤ (2000 * (DR R * L) + (2 / 5) ^ n * N₀) * (endR s + ε) * (1 + s.2)) ∧
        (∀ i a, ∀ s ∈ upper, |pd a (ww e f i) s|
          ≤ (2000 * (DR R * L) + (2 / 5) ^ (n + 1) * N₀) * (s.2 * (endR s + ε))) := by
      have st : ∀ n : ℕ,
          (∀ i, ∀ s ∈ upper, |pd 1 (ww e f i) s|
            ≤ (2000 * (DR R * L) + (2 / 5) ^ n * N₀) * (s.2 * (endR s + ε))) →
          (∀ i a, ∀ s ∈ upper, K * |pd a (ww e f i) s|
            ≤ (2000 * (DR R * L) + (2 / 5) ^ n * N₀) * (endR s + ε) * (1 + s.2)) →
          (∀ i a, ∀ s ∈ upper, |pd a (ww e f i) s|
            ≤ (2000 * (DR R * L) + (2 / 5) ^ (n + 1) * N₀) * (s.2 * (endR s + ε))) := by
        intro n a1 a2 i a s hs
        have := grad_step h hK hc (by positivity) hε a1 a2 i a s hs
        refine this.trans (le_of_eq ?_)
        rw [pow_succ]; ring
      intro n
      induction n with
      | zero =>
        have s1 : ∀ i, ∀ s ∈ upper, |pd 1 (ww e f i) s|
            ≤ (2000 * (DR R * L) + (2 / 5) ^ 0 * N₀) * (s.2 * (endR s + ε)) := by
          intro i s hs
          have hz : 0 < s.2 := hs
          have hr := rr_pos s
          refine (start1 i s hs).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rw [pow_zero]; linarith
        have s2 : ∀ i a, ∀ s ∈ upper, K * |pd a (ww e f i) s|
            ≤ (2000 * (DR R * L) + (2 / 5) ^ 0 * N₀) * (endR s + ε) * (1 + s.2) := by
          intro i a s hs
          have hz : 0 < s.2 := hs
          have hr := rr_pos s
          refine (start2 i a s hs).trans ?_
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [pow_zero]; linarith
        exact ⟨s1, s2, st 0 s1 s2⟩
      | succ n ih =>
        obtain ⟨-, -, i3⟩ := ih
        have s2 : ∀ i a, ∀ s ∈ upper, K * |pd a (ww e f i) s|
            ≤ (2000 * (DR R * L) + (2 / 5) ^ (n + 1) * N₀) * (endR s + ε) * (1 + s.2) := by
          intro i a s hs
          have hz : 0 < s.2 := hs
          have hr := rr_pos s
          have b9 : K * |pd a (ww e f i) s| ≤ 1 * |pd a (ww e f i) s| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have b10 := i3 i a s hs
          have b11 : 0 ≤ (2000 * (DR R * L) + (2 / 5) ^ (n + 1) * N₀) * (endR s + ε) := by positivity
          linarith
        exact ⟨fun i => i3 i 1, s2, st _ (fun i => i3 i 1) s2⟩
    intro i a s hs
    have lim : Tendsto (fun n : ℕ => (2000 * (DR R * L) + (2 / 5 : ℝ) ^ (n + 1) * N₀)
        * (s.2 * (endR s + ε))) atTop (𝓝 ((2000 * (DR R * L) + 0 * N₀) * (s.2 * (endR s + ε)))) :=
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).mul_const _).const_add _).mul_const _
    have := ge_of_tendsto' lim fun n => (iter n).2.2 i a s hs
    simpa using this
  intro i a s hs
  have hz : 0 < s.2 := hs
  have lim : Tendsto (fun ε : ℝ => 2000 * (DR R * L) * (s.2 * (endR s + ε))) (𝓝[>] 0)
      (𝓝 (2000 * (DR R * L) * (s.2 * (endR s + 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε i a s hs

/-- **Common core of `PieceB` and `PieceBStrong`**, with separate constants. -/
theorem ends_core (h : SmallSol K e f) (hK : K ≤ 1 / 100) (hc : ∀ i, CompData R L (ee e i)) :
    ∀ s ∈ upper, ‖f s - extRef e s‖ ≤ 4000 * DR R * L * endWeight s ∧
      ‖fderiv ℝ (fun s' => f s' - extRef e s') s‖ ≤ 4000 * DR R * L * endWeight s / s.2 := by
  intro s hs
  have hz : 0 < s.2 := hs
  have hP0 : 0 ≤ DR R * L := mul_nonneg (DR_pos R).le (hc 0).L_nonneg
  have hr := rr_pos s
  have hfun : (fun s' => f s' - extRef e s') = fun s' => (ww e f 0 s', ww e f 1 s') := by
    ext s' <;> simp [ww, ff, ee, fu, fv, extRef, cext] <;> ring
  constructor
  · have hv : ∀ i, |ww e f i s| ≤ 24 * (DR R * L) * endWeight s := fun i => by
      have := value_bound (h.qq_le' hK) (h.comp i).1 (h.comp i).2.1 (h.comp i).2.2.2.2.2 (hc i) s hs
      have c5 : ww e f i s = ff f i s - cext (ee e i) s := by unfold ww; ring
      rwa [c5]
    have h1 : f s - extRef e s = (ww e f 0 s, ww e f 1 s) := congrFun hfun s
    rw [h1]
    have h2 : 0 ≤ DR R * L * endWeight s := by rw [endWeight_eq]; positivity
    exact max_le (by have := hv 0; rw [Real.norm_eq_abs]; linarith)
      (by have := hv 1; rw [Real.norm_eq_abs]; linarith)
  · have hg := gradient_bound h hK hc
    have hW : 4000 * DR R * L * endWeight s / s.2 = 4000 * (DR R * L) * (s.2 * endR s) := by
      rw [endWeight_eq]; field_simp
    rw [hW, hfun]
    have d0 := (cd2_diff (ww_cd h hc hs 0)).hasFDerivAt
    have d1 := (cd2_diff (ww_cd h hc hs 1)).hasFDerivAt
    rw [(d0.prodMk d1).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hx : x = x.1 • pbasis 0 + x.2 • pbasis 1 := by ext <;> simp [pbasis]
    have hi : ∀ i, |fderiv ℝ (ww e f i) s x| ≤ 4000 * (DR R * L) * (s.2 * endR s) * ‖x‖ := by
      intro i
      have e1 : fderiv ℝ (ww e f i) s x
          = x.1 * pd 0 (ww e f i) s + x.2 * pd 1 (ww e f i) s := by
        conv_lhs => rw [hx]
        rw [map_add, map_smul, map_smul]; rfl
      have n1 : |x.1| ≤ ‖x‖ := norm_fst_le x
      have n2 : |x.2| ≤ ‖x‖ := norm_snd_le x
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have m1 := mul_le_mul n1 (hg i 0 s hs) (abs_nonneg _) (norm_nonneg _)
      have m2 := mul_le_mul n2 (hg i 1 s hs) (abs_nonneg _) (norm_nonneg _)
      linarith
    exact max_le (hi 0) (hi 1)

lemma compData_of {e : ℝ → ℝ × ℝ} (he : ContDiff ℝ ∞ e) (h0 : ∀ y, ‖e y‖ ≤ L)
    (h1 : ∀ y, ‖deriv e y‖ ≤ L) (h2 : ∀ y, ‖deriv (deriv e) y‖ ≤ L)
    (hR : ∀ y, R < |y| → e y = 0) (i : Fin 2) : CompData R L (ee e i) := by
  have he2 : ContDiff ℝ 2 e := contDiff_infty.1 he 2
  have he1 : ContDiff ℝ 1 (deriv e) := by
    have h2 : ContDiff ℝ (1 + 1) e := by simpa [one_add_one_eq_two] using he2
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  have d1 : ∀ y, HasDerivAt e (deriv e y) y := fun y =>
    (he2.differentiable (by norm_num) y).hasDerivAt
  have d2 : ∀ y, HasDerivAt (deriv e) (deriv (deriv e) y) y := fun y =>
    (he1.differentiable (by norm_num) y).hasDerivAt
  by_cases hi : i = 0
  · have e0 : ee e i = fun y => (e y).1 := by ext; simp [ee, hi]
    have e1 : deriv (fun y => (e y).1) = fun y => (deriv e y).1 := by
      ext y; exact (d1 y).hasFDerivAt.fst.hasDerivAt.deriv.trans (by simp)
    have e2 : deriv (fun y => (deriv e y).1) = fun y => (deriv (deriv e) y).1 := by
      ext y; exact (d2 y).hasFDerivAt.fst.hasDerivAt.deriv.trans (by simp)
    rw [e0]
    exact ⟨he2.fst, fun y => (norm_fst_le _).trans (h0 y),
      fun y => by rw [e1]; exact (norm_fst_le _).trans (h1 y),
      fun y => by rw [e1, e2]; exact (norm_fst_le _).trans (h2 y), fun y hy => by simp [hR y hy]⟩
  · have e0 : ee e i = fun y => (e y).2 := by ext; simp [ee, hi]
    have e1 : deriv (fun y => (e y).2) = fun y => (deriv e y).2 := by
      ext y; exact (d1 y).hasFDerivAt.snd.hasDerivAt.deriv.trans (by simp)
    have e2 : deriv (fun y => (deriv e y).2) = fun y => (deriv (deriv e) y).2 := by
      ext y; exact (d2 y).hasFDerivAt.snd.hasDerivAt.deriv.trans (by simp)
    rw [e0]
    exact ⟨he2.snd, fun y => (norm_snd_le _).trans (h0 y),
      fun y => by rw [e1]; exact (norm_snd_le _).trans (h1 y),
      fun y => by rw [e1, e2]; exact (norm_snd_le _).trans (h2 y), fun y hy => by simp [hR y hy]⟩

/-- **Piece B, quantitative form.** -/
theorem pieceBStrong : PieceBStrong :=
  ⟨1 / 100, by norm_num, fun R => ⟨4000 * DR R, fun _ hK _ _ he h1 h2 hR hf =>
    ends_core hf hK.2 (compData_of he.smooth he.small h1 h2 hR)⟩⟩

/-- **Piece B.** -/
theorem pieceB : PieceB := by
  refine ⟨1 / 100, by norm_num, fun K hK e f he hf => ?_⟩
  have he2 : ContDiff ℝ 2 e := contDiff_infty.1 he.smooth 2
  have he1 : ContDiff ℝ 1 (deriv e) := by
    have h2 : ContDiff ℝ (1 + 1) e := by simpa [one_add_one_eq_two] using he2
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  obtain ⟨L₁, hL₁⟩ := he.compact.deriv.exists_bound_of_continuous he1.continuous
  obtain ⟨L₂, hL₂⟩ := he.compact.deriv.deriv.exists_bound_of_continuous
    (he1.continuous_deriv le_rfl)
  obtain ⟨R, hR⟩ := he.compact.isBounded.subset_closedBall 0
  refine ⟨4000 * DR R * max K (max L₁ L₂), ends_core hf hK (compData_of he.smooth
    (fun y => (he.small y).trans (le_max_left _ _))
    (fun y => (hL₁ y).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun y => (hL₂ y).trans ((le_max_right _ _).trans (le_max_right _ _))) fun y hy => ?_)⟩
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have := hR hm
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  linarith

end CleanHRT
