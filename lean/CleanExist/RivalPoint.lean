import CleanExist.RivalAlg
import CleanExist.RivalFrame

/-!
# Rivals, part 4: two functions that have no maximum on an extremal surface
-/

open Filter Topology Set

noncomputable section
namespace CleanHRT.Rival

/-- `N = 1 - u v + y² + z²`. -/
def NN (p : Bulk) : ℝ := 1 + mink p p

lemma J2.nn {c : ℝ → Bulk} {p m h : Bulk} (hc : ∀ μ, J2 (fun t => c t μ) (p μ) (m μ) (h μ)) :
    J2 (fun t => NN (c t)) (NN p) (2 * mink p m) (2 * mink m m + 2 * mink p h) := by
  have h0 := (hc 0).mul (hc 0); have h1 := (hc 1).mul (hc 1)
  have h2 := (hc 2).mul (hc 2); have h3 := (hc 3).mul (hc 3)
  have hh := (J2.const 1).add ((((J2.const 0).sub h0).add h1).add h2 |>.add h3)
  have e : (fun t => NN (c t)) = fun t => 1 + (0 - c t 0 * c t 0 + c t 1 * c t 1
      + c t 2 * c t 2 + c t 3 * c t 3) := by funext t; simp [NN, mink]
  rw [e]
  refine hh.congr ?_ ?_ ?_ <;> simp only [NN, mink] <;> ring

variable {C : Set Bulk} {p : Bulk} {c1 c2 : ℝ → Bulk} {m1 m2 h1 h2 : Bulk} {β1 β2 : ℝ}

lemma Frame.zero (F : Frame C p c1 c2 m1 m2 h1 h2 β1 β2) : c1 0 = p ∧ c2 0 = p :=
  ⟨funext fun μ => (F.j1 μ).1, funext fun μ => (F.j2 μ).1⟩

/-- `𝓛 N = 0`. -/
lemma Frame.nn (F : Frame C p c1 c2 m1 m2 h1 h2 β1 β2) (hz : 0 < p 3) :
    (2 * mink m1 m1 + 2 * mink p h1) + (2 * mink m2 m2 + 2 * mink p h2)
      + (β1 * (2 * mink p m1) + β2 * (2 * mink p m2)) = 0 := by
  have e0 := F.eq 0; have e1 := F.eq 1; have e2 := F.eq 2; have e3 := F.eq 3
  simp at e0 e1 e2 e3
  rw [F.o11, F.o22]
  have e3' : p 3 * (h1 3 + h2 3 + (β1 * m1 3 + β2 * m2 3)) = -2 := by rw [e3]; field_simp
  simp only [mink]
  linear_combination -2 * p 0 * e0 + 2 * p 1 * e1 + 2 * p 2 * e2 + 2 * e3'

/-- The second derivative test on the surface. -/
lemma Frame.test (F : Frame C p c1 c2 m1 m2 h1 h2 β1 β2) {H : Bulk → ℝ} (hH : IsMaxOn H C p)
    {a a1 a2 b b1 b2 : ℝ} (J1 : J2 (fun t => H (c1 t)) a a1 a2)
    (J2' : J2 (fun t => H (c2 t)) b b1 b2) : a2 + b2 + (β1 * a1 + β2 * b1) ≤ 0 := by
  have k1 := J1.max (by
    filter_upwards [F.mem1] with t ht; simp only [F.zero.1]; exact hH ht)
  have k2 := J2'.max (by
    filter_upwards [F.mem2] with t ht; simp only [F.zero.2]; exact hH ht)
  rw [k1.1, k2.1]; linarith [k1.2, k2.2]

/-- `α t + β x - c - ε N - ε' z` has no maximum. -/
theorem Frame.no_max_linear (F : Frame C p c1 c2 m1 m2 h1 h2 β1 β2) (hz : 0 < p 3)
    {α β c ε ε' : ℝ} (hε' : 0 < ε')
    (hH : IsMaxOn (fun q : Bulk => α * q 0 + β * q 1 - c - ε * NN q - ε' * q 3) C p) : False := by
  have J : ∀ {c' : ℝ → Bulk} {m h : Bulk}, (∀ μ, J2 (fun t => c' t μ) (p μ) (m μ) (h μ)) →
      J2 (fun t => α * c' t 0 + β * c' t 1 - c - ε * NN (c' t) - ε' * c' t 3) _ _ _ :=
    fun hc => ((((((J2.const α).mul (hc 0)).add ((J2.const β).mul (hc 1))).sub (J2.const c)).sub
      ((J2.const ε).mul (J2.nn hc))).sub ((J2.const ε').mul (hc 3)))
  have k := F.test hH (J F.j1) (J F.j2)
  have e0 := F.eq 0; have e1 := F.eq 1; have e3 := F.eq 3
  simp at e0 e1 e3
  have eN := F.nn hz
  have hpos : 0 < ε' * (2 / p 3) := by positivity
  have : α * 0 + β * 0 - ε * 0 - ε' * (-2 / p 3) ≤ 0 := by
    refine le_of_eq_of_le ?_ k
    linear_combination -α * e0 - β * e1 + ε * eN + ε' * e3
  rw [neg_div] at this
  linarith

/-- The arithmetic of the comparison, with all the derivatives as numbers. -/
lemma core {K z a b lam Uy Uz Vy Vz Uyy Uyz Uzz Vyy Vyz Vzz y1 y2 z1 z2 a1 a2 b1 b2
    q00 q01 q11 : ℝ} (hK : K ≤ 1 / 100) (hz : 0 < z)
    (hUy : |Uy| ≤ K) (hUz : |Uz| ≤ K) (hVy : |Vy| ≤ K) (hVz : |Vz| ≤ K)
    (hUyy : |Uyy| ≤ K / (1 + z)) (hUyz : |Uyz| ≤ K / (1 + z)) (hUzz : |Uzz| ≤ K / (1 + z))
    (hVyy : |Vyy| ≤ K / (1 + z)) (hVyz : |Vyz| ≤ K / (1 + z)) (hVzz : |Vzz| ≤ K / (1 + z))
    (hq00 : q00 = -(Uy * Vy)) (hq01 : q01 = -(Uy * Vz + Uz * Vy) / 2) (hq11 : q11 = -(Uz * Vz))
    (gU : (1 + q11) * Uyy - 2 * q01 * Uyz + (1 + q00) * Uzz
      - 2 * ((1 + q00) * (1 + q11) - q01 ^ 2) * (Uz / z) = 0)
    (gV : (1 + q11) * Vyy - 2 * q01 * Vyz + (1 + q00) * Vzz
      - 2 * ((1 + q00) * (1 + q11) - q01 ^ 2) * (Vz / z) = 0)
    (o11 : -((a1 + (Uy * y1 + Uz * z1)) * (b1 + (Vy * y1 + Vz * z1))) + y1 ^ 2 + z1 ^ 2 = 1)
    (o22 : -((a2 + (Uy * y2 + Uz * z2)) * (b2 + (Vy * y2 + Vz * z2))) + y2 ^ 2 + z2 ^ 2 = 1)
    (o12 : -((a1 + (Uy * y1 + Uz * z1)) * (b2 + (Vy * y2 + Vz * z2))
      + (a2 + (Uy * y2 + Uz * z2)) * (b1 + (Vy * y1 + Vz * z1))) / 2 + y1 * y2 + z1 * z2 = 0)
    (ha : |a| ≤ 2 * K) (hb : |b| ≤ 2 * K) (hQ : 0 < a ^ 2 + b ^ 2)
    (hlam : a ^ 2 + b ^ 2 ≤ 2 * lam * (1 + z)) :
    0 < 2 * (a * (-((y1 ^ 2 + y2 ^ 2) * Uyy + 2 * ((y1 * z1 + y2 * z2) * Uyz)
            + (z1 ^ 2 + z2 ^ 2) * Uzz) + 2 * (Uz / z)))
        + 2 * (b * (-((y1 ^ 2 + y2 ^ 2) * Vyy + 2 * ((y1 * z1 + y2 * z2) * Vyz)
            + (z1 ^ 2 + z2 ^ 2) * Vzz) + 2 * (Vz / z)))
        + 2 * (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) + 2 * lam / z := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hUy
  obtain ⟨hΔ1, w00, w01, w11⟩ := metric_small hK hUy hUz hVy hVz hq00 hq01 hq11
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (1 + q00) * (1 + q11) - q01 ^ 2 := ⟨_, rfl⟩
  rw [← hΔ] at hΔ1 gU gV
  have hΔ' : Δ ≠ 0 := by linarith
  obtain ⟨d00, h00⟩ : ∃ d, y1 ^ 2 + y2 ^ 2 = (1 + q11) / Δ + d := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨d01, h01⟩ : ∃ d, y1 * z1 + y2 * z2 = -q01 / Δ + d := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨d11, h11⟩ : ∃ d, z1 ^ 2 + z2 ^ 2 = (1 + q00) / Δ + d := ⟨_, (add_sub_cancel _ _).symm⟩
  have hG2 := Real.sq_sqrt (show 0 ≤ a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 by positivity)
  have hG := Real.sqrt_nonneg (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2)
  generalize √(a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) = G at hG2 hG
  have hn2 := Real.sq_sqrt (show 0 ≤ d00 ^ 2 + 2 * d01 ^ 2 + d11 ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (d00 ^ 2 + 2 * d01 ^ 2 + d11 ^ 2)
  generalize √(d00 ^ 2 + 2 * d01 ^ 2 + d11 ^ 2) = n at hn2 hn
  have hle := defect_le hK hUy hUz hVy hVz hq00 hq01 hq11 hG hG2 o11 o22 o12 hΔ hΔ1 w00 w01 w11
    h00 h01 h11 hn hn2
  have red : ∀ {Wyy Wyz Wzz Wz : ℝ}, (1 + q11) * Wyy - 2 * q01 * Wyz + (1 + q00) * Wzz
      - 2 * Δ * (Wz / z) = 0 →
      -((y1 ^ 2 + y2 ^ 2) * Wyy + 2 * ((y1 * z1 + y2 * z2) * Wyz) + (z1 ^ 2 + z2 ^ 2) * Wzz)
        + 2 * (Wz / z) = -(d00 * Wyy + 2 * (d01 * Wyz) + d11 * Wzz) := by
    intro Wyy Wyz Wzz Wz h
    rw [h00, h01, h11]
    generalize Wz / z = X at h ⊢
    have : 2 * X = ((1 + q11) * Wyy - 2 * q01 * Wyz + (1 + q00) * Wzz) / Δ := by
      rw [eq_div_iff hΔ']; linear_combination -h
    rw [this]; ring
  rw [red gU, red gV, ← hG2]
  exact final_pos hK0 hK hz ha hb hQ hG hle
    (by rw [abs_neg]; exact contract_le hUyy hUyz hUzz hn hn2)
    (by rw [abs_neg]; exact contract_le hVyy hVyz hVzz hn hn2) hlam

/-- The function of the comparison: `|δ|² - λ (1 + z) - ε N`. -/
def cmp (U V : Plane → ℝ) (lam ε : ℝ) (q : Bulk) : ℝ :=
  (q 0 - q 1 - U (q 2, q 3)) * (q 0 - q 1 - U (q 2, q 3))
    + (q 0 + q 1 - V (q 2, q 3)) * (q 0 + q 1 - V (q 2, q 3)) - lam * (1 + q 3) - ε * NN q

theorem Frame.no_max_cmp (F : Frame C p c1 c2 m1 m2 h1 h2 β1 β2) (hz : 0 < p 3)
    {K lam ε : ℝ} {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ} (hK : K ≤ 1 / 100) (hf : SmallSol K e f)
    (ha : |p 0 - p 1 - fu f (p 2, p 3)| ≤ 2 * K) (hb : |p 0 + p 1 - fv f (p 2, p 3)| ≤ 2 * K)
    (hQ : 0 < (p 0 - p 1 - fu f (p 2, p 3)) ^ 2 + (p 0 + p 1 - fv f (p 2, p 3)) ^ 2)
    (hlam : (p 0 - p 1 - fu f (p 2, p 3)) ^ 2 + (p 0 + p 1 - fv f (p 2, p 3)) ^ 2
      ≤ 2 * lam * (1 + p 3))
    (hH : IsMaxOn (cmp (fu f) (fv f) lam ε) C p) : False := by
  have hs : ((p 2, p 3) : Plane) ∈ upper := hz
  have hc : ContDiffAt ℝ 2 f (p 2, p 3) := hf.smooth.contDiffAt (isOpen_upper.mem_nhds hs)
  have J : ∀ {c' : ℝ → Bulk} {m h : Bulk}, (∀ μ, J2 (fun t => c' t μ) (p μ) (m μ) (h μ)) →
      J2 (fun t => cmp (fu f) (fv f) lam ε (c' t)) _ _ _ := fun h =>
    have A := ((h 0).sub (h 1)).sub (J2.comp₂ (F := fu f) hc.fst (h 2) (h 3))
    have B := ((h 0).add (h 1)).sub (J2.comp₂ (F := fv f) hc.snd (h 2) (h 3))
    (((A.mul A).add (B.mul B)).sub ((J2.const lam).mul ((J2.const 1).add (h 3)))).sub
      ((J2.const ε).mul (J2.nn h))
  have k := F.test hH (J F.j1) (J F.j2)
  have e0 := F.eq 0; have e1 := F.eq 1; have e2 := F.eq 2; have e3 := F.eq 3
  simp at e0 e1 e2 e3
  have eN := F.nn hz
  have o11 := F.o11; have o22 := F.o22; have o12 := F.o12
  obtain ⟨g1, g2⟩ := hf.eq _ hs
  simp only [graphOp] at g1 g2
  simp only [mink] at o11 o22 o12
  have hd := hf.d1 _ hs
  have hdd := hf.d2 _ hs
  have q00 : qq f 0 0 (p 2, p 3) = -(pd 0 (fu f) (p 2, p 3) * pd 0 (fv f) (p 2, p 3)) := by
    unfold qq; ring
  have q01 : qq f 0 1 (p 2, p 3) = -(pd 0 (fu f) (p 2, p 3) * pd 1 (fv f) (p 2, p 3)
      + pd 1 (fu f) (p 2, p 3) * pd 0 (fv f) (p 2, p 3)) / 2 := by unfold qq; ring
  have q11 : qq f 1 1 (p 2, p 3) = -(pd 1 (fu f) (p 2, p 3) * pd 1 (fv f) (p 2, p 3)) := by
    unfold qq; ring
  have key := core (z := p 3) (lam := lam) (y1 := m1 2) (y2 := m2 2) (z1 := m1 3) (z2 := m2 3)
    (a1 := m1 0 - m1 1 - (pd 0 (fu f) (p 2, p 3) * m1 2 + pd 1 (fu f) (p 2, p 3) * m1 3))
    (a2 := m2 0 - m2 1 - (pd 0 (fu f) (p 2, p 3) * m2 2 + pd 1 (fu f) (p 2, p 3) * m2 3))
    (b1 := m1 0 + m1 1 - (pd 0 (fv f) (p 2, p 3) * m1 2 + pd 1 (fv f) (p 2, p 3) * m1 3))
    (b2 := m2 0 + m2 1 - (pd 0 (fv f) (p 2, p 3) * m2 2 + pd 1 (fv f) (p 2, p 3) * m2 3))
    hK hz (hd 0).1 (hd 1).1 (hd 0).2 (hd 1).2 (hdd 0 0).1 (hdd 0 1).1 (hdd 1 1).1
    (hdd 0 0).2 (hdd 0 1).2 (hdd 1 1).2 q00 q01 q11 g1 g2
    (by linear_combination o11) (by linear_combination o22) (by linear_combination o12)
    ha hb hQ hlam
  have hzz : (-2 / p 3) = -2 * (1 / p 3) := by ring
  refine absurd k (not_le.2 (lt_of_lt_of_eq key ?_))
  rw [hzz] at e3
  generalize p 0 - p 1 - fu f (p 2, p 3) = a at *
  generalize p 0 + p 1 - fv f (p 2, p 3) = b at *
  have hl : ∀ w : ℝ, w / p 3 = w * (1 / p 3) := fun w => div_eq_mul_one_div w (p 3)
  rw [hl (2 * lam), hl (pd 1 (fu f) (p 2, p 3)), hl (pd 1 (fv f) (p 2, p 3))]
  generalize 1 / p 3 = zi at *
  linear_combination -2 * a * (e0 - e1 - pd 0 (fu f) (p 2, p 3) * e2 - pd 1 (fu f) (p 2, p 3) * e3)
    - 2 * b * (e0 + e1 - pd 0 (fv f) (p 2, p 3) * e2 - pd 1 (fv f) (p 2, p 3) * e3)
    + lam * e3 + ε * eN

end CleanHRT.Rival
