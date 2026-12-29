import Mathlib

/-!
# Rivals, part 1: the algebra at a maximum point

All statements are about real numbers. `p = (y₁ y₂; z₁ z₂)` is the `(y, z)` part of a
mink-orthonormal frame, `m = 1 + q` the flat induced metric of the graph, `P = p pᵀ`.
-/

namespace CleanHRT.Rival

lemma small_cs (a b : ℝ) {q r : ℝ} (hq : |q| ≤ 1 / 100) (hr : |r| ≤ 1 / 100) :
    (a * q + b * r) ^ 2 ≤ 1 / 100 * (a ^ 2 + b ^ 2) := by
  have h1 : q ^ 2 ≤ (1 / 100) ^ 2 := sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2
  have h2 : r ^ 2 ≤ (1 / 100) ^ 2 := sq_le_sq' (abs_le.1 hr).1 (abs_le.1 hr).2
  calc (a * q + b * r) ^ 2 ≤ (q ^ 2 + r ^ 2) * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (a * r - b * q)]
    _ ≤ _ := by gcongr; linarith

/-- `D = P - M⁻¹` is controlled by `pᵀ M p - 1`, whatever the rank of `p`. -/
lemma inv_defect {q00 q01 q11 y1 y2 z1 z2 d00 d01 d11 e11 e12 e22 : ℝ}
    (h00 : |q00| ≤ 1 / 100) (h01 : |q01| ≤ 1 / 100) (h11 : |q11| ≤ 1 / 100)
    (hc00 : (y1 ^ 2 + y2 ^ 2) * (1 + q00) + (y1 * z1 + y2 * z2) * q01 - 1
      = d00 * (1 + q00) + d01 * q01)
    (hc01 : (y1 ^ 2 + y2 ^ 2) * q01 + (y1 * z1 + y2 * z2) * (1 + q11)
      = d00 * q01 + d01 * (1 + q11))
    (hc10 : (y1 * z1 + y2 * z2) * (1 + q00) + (z1 ^ 2 + z2 ^ 2) * q01
      = d01 * (1 + q00) + d11 * q01)
    (hc11 : (y1 * z1 + y2 * z2) * q01 + (z1 ^ 2 + z2 ^ 2) * (1 + q11) - 1
      = d01 * q01 + d11 * (1 + q11))
    (he11 : e11 = (1 + q00) * y1 ^ 2 + 2 * q01 * (y1 * z1) + (1 + q11) * z1 ^ 2 - 1)
    (he12 : e12 = (1 + q00) * (y1 * y2) + q01 * (y1 * z2 + y2 * z1) + (1 + q11) * (z1 * z2))
    (he22 : e22 = (1 + q00) * y2 ^ 2 + 2 * q01 * (y2 * z2) + (1 + q11) * z2 ^ 2 - 1) :
    d00 ^ 2 + 2 * d01 ^ 2 + d11 ^ 2 ≤ 2 * (e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2) := by
  have key : e11 ^ 2 + 2 * e12 ^ 2 + e22 ^ 2
      = (d00 * (1 + q00) + d01 * q01) ^ 2
        + 2 * (d00 * q01 + d01 * (1 + q11)) * (d01 * (1 + q00) + d11 * q01)
        + (d01 * q01 + d11 * (1 + q11)) ^ 2 := by
    rw [← hc00, ← hc01, ← hc10, ← hc11, he11, he12, he22]; ring
  rw [key]
  have s1 := small_cs d00 d01 h00 h01
  have s2 := small_cs d01 d11 h01 h11
  have s3 := small_cs d00 d01 h01 h11
  have s4 := small_cs d01 d11 h00 h01
  generalize hA : d00 * q00 + d01 * q01 = A at *
  generalize hB : d01 * q01 + d11 * q11 = B at *
  generalize hC : d00 * q01 + d01 * q11 = C at *
  generalize hD : d01 * q00 + d11 * q01 = D at *
  have e1 : d00 * (1 + q00) + d01 * q01 = d00 + A := by rw [← hA]; ring
  have e2 : d01 * q01 + d11 * (1 + q11) = d11 + B := by rw [← hB]; ring
  have e3 : d00 * q01 + d01 * (1 + q11) = d01 + C := by rw [← hC]; ring
  have e4 : d01 * (1 + q00) + d11 * q01 = d01 + D := by rw [← hD]; ring
  rw [e1, e2, e3, e4]
  have r1 : 3 / 4 * d00 ^ 2 - 3 * A ^ 2 ≤ (d00 + A) ^ 2 := by nlinarith [sq_nonneg (d00 + 4 * A)]
  have r2 : 3 / 4 * d11 ^ 2 - 3 * B ^ 2 ≤ (d11 + B) ^ 2 := by nlinarith [sq_nonneg (d11 + 4 * B)]
  have r3 : 3 / 2 * d01 ^ 2 - 5 * (C ^ 2 + D ^ 2) ≤ 2 * (d01 + C) * (d01 + D) := by
    nlinarith [sq_nonneg (d01 + 4 * C), sq_nonneg (d01 + 4 * D), sq_nonneg (C + D)]
  linarith [sq_nonneg d00, sq_nonneg d01, sq_nonneg d11]

lemma abs_mul_le_half {a b G : ℝ} (h : a ^ 2 + b ^ 2 ≤ G ^ 2) : |a * b| ≤ G ^ 2 / 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- One slope component along one frame vector. -/
lemma slope_le {K r s t y z : ℝ} (hr : 0 ≤ r) (hs : |s| ≤ K) (ht : |t| ≤ K)
    (h : y ^ 2 + z ^ 2 ≤ r ^ 2) : |s * y + t * z| ≤ 3 / 2 * (K * r) := by
  have hK : 0 ≤ K := (abs_nonneg s).trans hs
  have hy : 0 ≤ |y| := abs_nonneg y
  have hz : 0 ≤ |z| := abs_nonneg z
  have h1 : |y| + |z| ≤ 3 / 2 * r := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    nlinarith [sq_nonneg (|y| - |z|), sq_abs y, sq_abs z]
  calc |s * y + t * z| ≤ |s * y| + |t * z| := abs_add_le _ _
    _ = |s| * |y| + |t| * |z| := by rw [abs_mul, abs_mul]
    _ ≤ K * |y| + K * |z| := by gcongr
    _ = K * (|y| + |z|) := by ring
    _ ≤ K * (3 / 2 * r) := by gcongr
    _ = _ := by ring

/-- `pᵀ M p - 1` is small. -/
lemma frame_le {K Uy Uz Vy Vz y1 y2 z1 z2 a1 a2 b1 b2 G r q00 q01 q11 : ℝ}
    (hUy : |Uy| ≤ K) (hUz : |Uz| ≤ K) (hVy : |Vy| ≤ K) (hVz : |Vz| ≤ K)
    (hq00 : q00 = -(Uy * Vy)) (hq01 : q01 = -(Uy * Vz + Uz * Vy) / 2) (hq11 : q11 = -(Uz * Vz))
    (hG : 0 ≤ G) (hG2 : G ^ 2 = a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2)
    (hr0 : 0 ≤ r) (hr2 : r ^ 2 = y1 ^ 2 + y2 ^ 2 + z1 ^ 2 + z2 ^ 2)
    (o11 : -((a1 + (Uy * y1 + Uz * z1)) * (b1 + (Vy * y1 + Vz * z1))) + y1 ^ 2 + z1 ^ 2 = 1)
    (o22 : -((a2 + (Uy * y2 + Uz * z2)) * (b2 + (Vy * y2 + Vz * z2))) + y2 ^ 2 + z2 ^ 2 = 1)
    (o12 : -((a1 + (Uy * y1 + Uz * z1)) * (b2 + (Vy * y2 + Vz * z2))
      + (a2 + (Uy * y2 + Uz * z2)) * (b1 + (Vy * y1 + Vz * z1))) / 2 + y1 * y2 + z1 * z2 = 0) :
    ((1 + q00) * y1 ^ 2 + 2 * q01 * (y1 * z1) + (1 + q11) * z1 ^ 2 - 1) ^ 2
        ≤ (G ^ 2 + 3 * (K * r * G)) ^ 2 ∧
    ((1 + q00) * (y1 * y2) + q01 * (y1 * z2 + y2 * z1) + (1 + q11) * (z1 * z2)) ^ 2
        ≤ (G ^ 2 + 3 * (K * r * G)) ^ 2 ∧
    ((1 + q00) * y2 ^ 2 + 2 * q01 * (y2 * z2) + (1 + q11) * z2 ^ 2 - 1) ^ 2
        ≤ (G ^ 2 + 3 * (K * r * G)) ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hUy
  have α1 := slope_le (y := y1) (z := z1) hr0 hUy hUz (by linarith [sq_nonneg y2, sq_nonneg z2])
  have α2 := slope_le (y := y2) (z := z2) hr0 hUy hUz (by linarith [sq_nonneg y1, sq_nonneg z1])
  have β1 := slope_le (y := y1) (z := z1) hr0 hVy hVz (by linarith [sq_nonneg y2, sq_nonneg z2])
  have β2 := slope_le (y := y2) (z := z2) hr0 hVy hVz (by linarith [sq_nonneg y1, sq_nonneg z1])
  have qa1 := sq_nonneg a1; have qa2 := sq_nonneg a2
  have qb1 := sq_nonneg b1; have qb2 := sq_nonneg b2
  have hle : ∀ c : ℝ, c ^ 2 ≤ G ^ 2 → |c| ≤ G := fun c hc => abs_le_of_sq_le_sq hc hG
  have ha1 := hle a1 (by linarith)
  have ha2 := hle a2 (by linarith)
  have hb1 := hle b1 (by linarith)
  have hb2 := hle b2 (by linarith)
  have cr : ∀ {c d : ℝ}, |c| ≤ G → |d| ≤ 3 / 2 * (K * r) → |c * d| ≤ 3 / 2 * (K * r * G) :=
    fun {c d} hc hd => by
      rw [abs_mul]
      calc |c| * |d| ≤ G * (3 / 2 * (K * r)) := by gcongr
        _ = _ := by ring
  have k11 := abs_le.1 (abs_mul_le_half (a := a1) (b := b1) (G := G) (by linarith))
  have k22 := abs_le.1 (abs_mul_le_half (a := a2) (b := b2) (G := G) (by linarith))
  have k12 := abs_le.1 (abs_mul_le_half (a := a1) (b := b2) (G := G) (by linarith))
  have k21 := abs_le.1 (abs_mul_le_half (a := a2) (b := b1) (G := G) (by linarith))
  have j1 := abs_le.1 (cr ha1 β1); have j2 := abs_le.1 (cr hb1 α1)
  have j3 := abs_le.1 (cr ha2 β2); have j4 := abs_le.1 (cr hb2 α2)
  have j5 := abs_le.1 (cr ha1 β2); have j6 := abs_le.1 (cr ha2 β1)
  have j7 := abs_le.1 (cr hb1 α2); have j8 := abs_le.1 (cr hb2 α1)
  have i11 : (1 + q00) * y1 ^ 2 + 2 * q01 * (y1 * z1) + (1 + q11) * z1 ^ 2 - 1
      = a1 * b1 + a1 * (Vy * y1 + Vz * z1) + b1 * (Uy * y1 + Uz * z1) := by
    rw [hq00, hq01, hq11]; linear_combination o11
  have i22 : (1 + q00) * y2 ^ 2 + 2 * q01 * (y2 * z2) + (1 + q11) * z2 ^ 2 - 1
      = a2 * b2 + a2 * (Vy * y2 + Vz * z2) + b2 * (Uy * y2 + Uz * z2) := by
    rw [hq00, hq01, hq11]; linear_combination o22
  have i12 : (1 + q00) * (y1 * y2) + q01 * (y1 * z2 + y2 * z1) + (1 + q11) * (z1 * z2)
      = (a1 * b2 + a2 * b1 + a1 * (Vy * y2 + Vz * z2) + a2 * (Vy * y1 + Vz * z1)
      + b2 * (Uy * y1 + Uz * z1) + b1 * (Uy * y2 + Uz * z2)) / 2 := by
    rw [hq00, hq01, hq11]; linear_combination o12
  have hG2' : 0 ≤ G ^ 2 := sq_nonneg G
  rw [i11, i12, i22]
  exact ⟨sq_le_sq' (by linarith [k11.1, j1.1, j2.1]) (by linarith [k11.2, j1.2, j2.2]),
    sq_le_sq' (by linarith [k12.1, k21.1, j5.1, j6.1, j7.1, j8.1])
      (by linarith [k12.2, k21.2, j5.2, j6.2, j7.2, j8.2]),
    sq_le_sq' (by linarith [k22.1, j3.1, j4.1]) (by linarith [k22.2, j3.2, j4.2])⟩

lemma close_le {K G r n : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 100) (hG : 0 ≤ G)
    (_hn : 0 ≤ n) (hnE : n ≤ 3 * (G ^ 2 + 3 * (K * r * G))) (hr3 : r ^ 2 ≤ 3 + 2 * n) :
    n ≤ 7 * G ^ 2 + 24 * (K * G) := by
  have hKG : 0 ≤ K * G := by positivity
  have hG2 := sq_nonneg G
  rcases le_total r 2 with h | h
  · have : K * r * G ≤ 2 * (K * G) := by
      calc K * r * G = r * (K * G) := by ring
        _ ≤ _ := by gcongr
    linarith
  · have h7 : 4 ≤ r ^ 2 := by nlinarith
    have h8 : r ^ 2 ≤ 8 * n := by linarith
    have h9 : 9 * (K * r * G) ≤ r ^ 2 / 16 + 324 * (K * G) ^ 2 := by
      have := sq_nonneg (r / 4 - 18 * (K * G))
      calc 9 * (K * r * G) = r ^ 2 / 16 + 324 * (K * G) ^ 2 - (r / 4 - 18 * (K * G)) ^ 2 := by ring
        _ ≤ _ := by linarith
    have h10 : (K * G) ^ 2 ≤ 1 / 10000 * G ^ 2 := by
      rw [mul_pow]; gcongr; nlinarith
    linarith

/-- `|P - M⁻¹| ≤ 7 G² + 24 K G`. -/
lemma defect_le {K Uy Uz Vy Vz y1 y2 z1 z2 a1 a2 b1 b2 d00 d01 d11 G n Δ q00 q01 q11 : ℝ}
    (hK : K ≤ 1 / 100) (hUy : |Uy| ≤ K) (hUz : |Uz| ≤ K) (hVy : |Vy| ≤ K) (hVz : |Vz| ≤ K)
    (hq00 : q00 = -(Uy * Vy)) (hq01 : q01 = -(Uy * Vz + Uz * Vy) / 2) (hq11 : q11 = -(Uz * Vz))
    (hG : 0 ≤ G) (hG2 : G ^ 2 = a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2)
    (o11 : -((a1 + (Uy * y1 + Uz * z1)) * (b1 + (Vy * y1 + Vz * z1))) + y1 ^ 2 + z1 ^ 2 = 1)
    (o22 : -((a2 + (Uy * y2 + Uz * z2)) * (b2 + (Vy * y2 + Vz * z2))) + y2 ^ 2 + z2 ^ 2 = 1)
    (o12 : -((a1 + (Uy * y1 + Uz * z1)) * (b2 + (Vy * y2 + Vz * z2))
      + (a2 + (Uy * y2 + Uz * z2)) * (b1 + (Vy * y1 + Vz * z1))) / 2 + y1 * y2 + z1 * z2 = 0)
    (hΔ : Δ = (1 + q00) * (1 + q11) - q01 ^ 2) (hΔ1 : 97 / 100 ≤ Δ)
    (w00 : |q00| ≤ 1 / 100) (w01 : |q01| ≤ 1 / 100) (w11 : |q11| ≤ 1 / 100)
    (h00 : y1 ^ 2 + y2 ^ 2 = (1 + q11) / Δ + d00)
    (h01 : y1 * z1 + y2 * z2 = -q01 / Δ + d01)
    (h11 : z1 ^ 2 + z2 ^ 2 = (1 + q00) / Δ + d11)
    (hn : 0 ≤ n) (hn2 : n ^ 2 = d00 ^ 2 + 2 * d01 ^ 2 + d11 ^ 2) :
    n ≤ 7 * G ^ 2 + 24 * (K * G) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hUy
  have x2 := (abs_le.1 w00).2; have x6 := (abs_le.1 w11).2
  have hΔ0 : 0 < Δ := by linarith
  have hr0 : 0 ≤ √(y1 ^ 2 + y2 ^ 2 + z1 ^ 2 + z2 ^ 2) := Real.sqrt_nonneg _
  have hr2 := Real.sq_sqrt (show 0 ≤ y1 ^ 2 + y2 ^ 2 + z1 ^ 2 + z2 ^ 2 by positivity)
  generalize √(y1 ^ 2 + y2 ^ 2 + z1 ^ 2 + z2 ^ 2) = r at hr0 hr2
  obtain ⟨E11, E12, E22⟩ := frame_le hUy hUz hVy hVz hq00 hq01 hq11 hG hG2 hr0 hr2 o11 o22 o12
  have hΔ' : Δ ≠ 0 := hΔ0.ne'
  have inv := inv_defect (d00 := d00) (d01 := d01) (d11 := d11) (y1 := y1) (y2 := y2) (z1 := z1)
    (z2 := z2) w00 w01 w11
    (by rw [h00, h01]; field_simp; rw [hΔ]; ring) (by rw [h00, h01]; field_simp; ring)
    (by rw [h01, h11]; field_simp; ring) (by rw [h01, h11]; field_simp; rw [hΔ]; ring)
    rfl rfl rfl
  have hE0 : 0 ≤ G ^ 2 + 3 * (K * r * G) := by positivity
  have hnE : n ≤ 3 * (G ^ 2 + 3 * (K * r * G)) := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow]; linarith [sq_nonneg (G ^ 2 + 3 * (K * r * G))]
  refine close_le hK0 hK hG hn hnE ?_
  have t1 : (1 + q11) / Δ ≤ 3 / 2 := by rw [div_le_iff₀ hΔ0]; linarith
  have t2 : (1 + q00) / Δ ≤ 3 / 2 := by rw [div_le_iff₀ hΔ0]; linarith
  have t3 : d00 ≤ n := by
    apply abs_le_of_sq_le_sq' _ hn |>.2; linarith [sq_nonneg d01, sq_nonneg d11]
  have t4 : d11 ≤ n := by
    apply abs_le_of_sq_le_sq' _ hn |>.2; linarith [sq_nonneg d01, sq_nonneg d00]
  linarith

/-- The metric of a graph of slope at most `K`. -/
lemma metric_small {K Uy Uz Vy Vz q00 q01 q11 : ℝ}
    (hK : K ≤ 1 / 100) (hUy : |Uy| ≤ K) (hUz : |Uz| ≤ K) (hVy : |Vy| ≤ K) (hVz : |Vz| ≤ K)
    (hq00 : q00 = -(Uy * Vy)) (hq01 : q01 = -(Uy * Vz + Uz * Vy) / 2) (hq11 : q11 = -(Uz * Vz)) :
    97 / 100 ≤ (1 + q00) * (1 + q11) - q01 ^ 2 ∧
      |q00| ≤ 1 / 100 ∧ |q01| ≤ 1 / 100 ∧ |q11| ≤ 1 / 100 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hUy
  have pr : ∀ {a b : ℝ}, |a| ≤ K → |b| ≤ K → |a * b| ≤ 1 / 200 := fun {a b} ha hb => by
    rw [abs_mul]
    calc |a| * |b| ≤ K * K := by gcongr
      _ ≤ 1 / 200 := by nlinarith
  have w00 : |q00| ≤ 1 / 100 := by rw [hq00, abs_neg]; linarith [pr hUy hVy]
  have w11 : |q11| ≤ 1 / 100 := by rw [hq11, abs_neg]; linarith [pr hUz hVz]
  have w01 : |q01| ≤ 1 / 100 := by
    have h1 := abs_le.1 (pr hUy hVz); have h2 := abs_le.1 (pr hUz hVy)
    rw [hq01, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨?_, w00, w01, w11⟩
  obtain ⟨x1, x2⟩ := abs_le.1 w00
  obtain ⟨x3, x4⟩ := abs_le.1 w01
  obtain ⟨x5, x6⟩ := abs_le.1 w11
  have h1 : (99 / 100) * (99 / 100) ≤ (1 + q00) * (1 + q11) := by gcongr <;> linarith
  have h2 : q01 ^ 2 ≤ (1 / 100) ^ 2 := sq_le_sq' x3 x4
  linarith

/-- The error in the equation of one component of `δ`. -/
lemma contract_le {L n d00 d01 d11 Uyy Uyz Uzz : ℝ} (h1 : |Uyy| ≤ L) (h2 : |Uyz| ≤ L)
    (h3 : |Uzz| ≤ L) (hn : 0 ≤ n) (hn2 : n ^ 2 = d00 ^ 2 + 2 * d01 ^ 2 + d11 ^ 2) :
    |d00 * Uyy + 2 * (d01 * Uyz) + d11 * Uzz| ≤ 4 * (L * n) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans h1
  have hd : ∀ {c w : ℝ}, c ^ 2 ≤ n ^ 2 → |w| ≤ L → |c * w| ≤ L * n := fun {c w} hc hw => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hw (abs_le_of_sq_le_sq hc hn) (abs_nonneg _) hL
  have k1 := abs_le.1 (hd (c := d00) (by nlinarith [sq_nonneg d01, sq_nonneg d11]) h1)
  have k2 := abs_le.1 (hd (c := d01) (by nlinarith [sq_nonneg d00, sq_nonneg d11, sq_nonneg d01]) h2)
  have k3 := abs_le.1 (hd (c := d11) (by nlinarith [sq_nonneg d01, sq_nonneg d00]) h3)
  rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

/-- The final positivity. -/
lemma final_pos {K z a b G n La Lb lam : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 100) (hz : 0 < z)
    (ha : |a| ≤ 2 * K) (hb : |b| ≤ 2 * K) (hQ : 0 < a ^ 2 + b ^ 2) (hG : 0 ≤ G)
    (hn : n ≤ 7 * G ^ 2 + 24 * (K * G))
    (hLa : |La| ≤ 4 * (K / (1 + z) * n)) (hLb : |Lb| ≤ 4 * (K / (1 + z) * n))
    (hlam : a ^ 2 + b ^ 2 ≤ 2 * lam * (1 + z)) :
    0 < 2 * (a * La) + 2 * (b * Lb) + 2 * G ^ 2 + 2 * lam / z := by
  have hz1 : 0 < 1 + z := by linarith
  set w := 1 / (1 + z) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hz1]; linarith
  have hKw : K / (1 + z) = K * w := by rw [hw]; ring
  rw [hKw] at hLa hLb
  set c := |a| + |b| with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 4 * K := by linarith
  have hc2 : c ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hB : 4 * (K * w * n) ≤ 4 * (K * w * (7 * G ^ 2 + 24 * (K * G))) := by gcongr
  have h1 : -(c * (4 * (K * w * (7 * G ^ 2 + 24 * (K * G))))) ≤ a * La + b * Lb := by
    have t1 : |a * La| ≤ |a| * (4 * (K * w * (7 * G ^ 2 + 24 * (K * G)))) := by
      rw [abs_mul]; gcongr; exact hLa.trans hB
    have t2 : |b * Lb| ≤ |b| * (4 * (K * w * (7 * G ^ 2 + 24 * (K * G)))) := by
      rw [abs_mul]; gcongr; exact hLb.trans hB
    have := (abs_le.1 t1).1; have := (abs_le.1 t2).1
    rw [hc, add_mul]; linarith
  have h2 : c * (4 * (K * w * (7 * G ^ 2))) ≤ G ^ 2 / 2 := by
    calc c * (4 * (K * w * (7 * G ^ 2))) ≤ (4 * K) * (4 * (K * 1 * (7 * G ^ 2))) := by gcongr
      _ = 112 * K ^ 2 * G ^ 2 := by ring
      _ ≤ 1 / 2 * G ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have h3 : c * (4 * (K * w * (24 * (K * G)))) ≤ G ^ 2 / 2 + (a ^ 2 + b ^ 2) * w ^ 2 / 100 := by
    have t1 : c * (4 * (K * w * (24 * (K * G)))) = 96 * K ^ 2 * (c * w * G) := by ring
    have t2 : 96 * K ^ 2 ≤ 1 / 100 := by nlinarith
    have t3 : 0 ≤ c * w * G := by positivity
    have t4 : c * w * G ≤ (c * w) ^ 2 / 2 + G ^ 2 / 2 := by nlinarith [sq_nonneg (c * w - G)]
    have t5 : (c * w) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * w ^ 2 := by rw [mul_pow]; gcongr
    rw [t1]
    calc 96 * K ^ 2 * (c * w * G) ≤ 1 / 100 * (c * w * G) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg G]
  have h4 : (a ^ 2 + b ^ 2) * w ^ 2 ≤ 2 * lam / z := by
    have t1 : (a ^ 2 + b ^ 2) * w ≤ 2 * lam := by
      rw [hw, mul_one_div, div_le_iff₀ hz1]; exact hlam
    have t2 : w ≤ 1 / z := by rw [hw]; gcongr; linarith
    have hl : 0 ≤ 2 * lam := le_trans (by positivity) t1
    calc (a ^ 2 + b ^ 2) * w ^ 2 = (a ^ 2 + b ^ 2) * w * w := by ring
      _ ≤ 2 * lam * (1 / z) := by gcongr
      _ = _ := by ring
  have h5 : 0 < (a ^ 2 + b ^ 2) * w ^ 2 := by positivity
  have h6 : c * (4 * (K * w * (7 * G ^ 2 + 24 * (K * G))))
      = c * (4 * (K * w * (7 * G ^ 2))) + c * (4 * (K * w * (24 * (K * G)))) := by ring
  linarith

end CleanHRT.Rival
