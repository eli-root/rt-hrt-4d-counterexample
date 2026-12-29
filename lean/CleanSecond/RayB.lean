import CleanSecond.RayA

/-! Piece C, part B: size of the displacement, and of the differences from the linear solution,
at the point `s` that a light ray leaves from. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray
variable {P Q T : Plane → ℝ} {h K : ℝ}

lemma Hyp.K0 (H : Hyp P Q T h K) : 0 < K := one_pos.trans_le H.K1

lemma Hyp.dT (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) : DifferentiableAt ℝ T s :=
  (H.T1 s hs).differentiableAt (by norm_num)
lemma Hyp.dG (H : Hyp P Q T h K) (s : Plane) : DifferentiableAt ℝ (gr Q) s :=
  (gr_cd H.Q2).differentiable (by norm_num) s

/-- Sizes of `ψ` and `Dψ` in the two cases. -/
lemma Hyp.psi_near (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) (hr : rho s ≤ K)
    (a0 : |T s| ≤ K * s.2 ^ 3) (a1 : ‖fderiv ℝ T s‖ ≤ K * s.2 ^ 2) (b0 : ‖gr Q s‖ ≤ K)
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ K) :
    ‖psi Q T h s‖ ≤ h ^ 2 * K ^ 2 * s.2 ^ 3 ∧ ‖fderiv ℝ (psi Q T h) s‖ ≤ h ^ 2 * K ^ 3 * s.2 ^ 2 := by
  have hz : 0 < s.2 := hs
  have hK := H.K1
  have hK0 := H.K0
  have zK : s.2 ≤ K := (snd_le_rho s).trans hr
  obtain ⟨-, h1, h2⟩ := psi_bound (h := h) (H.dT hs) (H.dG s) a0 a1 b0 b1
  constructor
  · refine h1.trans ?_
    have : 0 ≤ h ^ 2 * K ^ 2 * s.2 ^ 3 := by positivity
    linarith
  · refine h2.trans ?_
    have e1 : h ^ 2 * K ^ 2 * s.2 ^ 2 * s.2 ≤ h ^ 2 * K ^ 2 * s.2 ^ 2 * K := by gcongr
    have e2 : h ^ 2 * K ^ 2 * s.2 ^ 2 * 1 ≤ h ^ 2 * K ^ 2 * s.2 ^ 2 * K := by gcongr
    linarith

/-- `x = z² / ρ³ ≤ y = z / ρ²`. -/
lemma xy_le {s : Plane} (hs : s ∈ upper) : s.2 ^ 2 / rho s ^ 3 ≤ s.2 / rho s ^ 2 ∧
    s.2 / rho s ^ 2 ≤ 1 / rho s ∧ 1 / rho s ≤ 1 ∧ s.2 ^ 2 / rho s ^ 3 ≤ s.2 := by
  have hz : 0 < s.2 := hs
  have hr := rhoS_pos s
  have h1 := one_le_rho s
  have h2 := snd_le_rho s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc s.2 ^ 2 * rho s ^ 2 = s.2 * rho s ^ 2 * s.2 := by ring
      _ ≤ s.2 * rho s ^ 2 * rho s := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc s.2 * rho s ≤ rho s * rho s := by gcongr
      _ = _ := by ring
  · exact (div_le_one hr).2 h1
  · rw [div_le_iff₀ (by positivity)]
    calc s.2 ^ 2 = s.2 * (s.2 * 1 * 1) := by ring
      _ ≤ s.2 * (rho s * rho s * rho s) := by gcongr
      _ = _ := by ring

lemma Hyp.psi_far (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper)
    (a0 : |T s| ≤ K) (a1 : ‖fderiv ℝ T s‖ ≤ K) (b0 : ‖gr Q s‖ ≤ K * (s.2 ^ 2 / rho s ^ 3))
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ K * (s.2 / rho s ^ 2)) :
    ‖psi Q T h s‖ ≤ h ^ 2 * K ^ 2 * (s.2 ^ 2 / rho s ^ 3) ∧
    ‖fderiv ℝ (psi Q T h) s‖ ≤ h ^ 2 * K ^ 2 * (s.2 / rho s ^ 2) := by
  have hz : 0 < s.2 := hs
  have hr := rhoS_pos s
  have hK0 := H.K0
  obtain ⟨-, h1, h2⟩ := psi_bound (h := h) (H.dT hs) (H.dG s) a0 a1 b0 b1
  constructor
  · refine h1.trans ?_
    have : 0 ≤ h ^ 2 * K ^ 2 * (s.2 ^ 2 / rho s ^ 3) := by positivity
    linarith
  · refine h2.trans ?_
    have e1 : h ^ 2 * K ^ 2 * (s.2 ^ 2 / rho s ^ 3) ≤ h ^ 2 * K ^ 2 * (s.2 / rho s ^ 2) := by
      gcongr ?_ * ?_
      exact (xy_le hs).1
    linarith

lemma Hyp.pw (H : Hyp P Q T h K) {n : ℕ} (hn : n ≤ 6) : h ^ 2 * K ^ n ≤ 1 / 100 := by
  refine le_trans ?_ H.hK
  have := H.K1
  gcongr

/-- `ψ` is small relative to `z`, and its derivative is small. -/
lemma Hyp.psi_small (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) :
    DifferentiableAt ℝ (psi Q T h) s ∧ ‖psi Q T h s‖ ≤ 1 / 100 * s.2 ∧
    ‖fderiv ℝ (psi Q T h) s‖ ≤ 1 / 100 := by
  have hz : 0 < s.2 := hs
  have hK0 := H.K0
  refine ⟨(psi_bound (h := h) (H.dT hs) (H.dG s) le_rfl le_rfl le_rfl le_rfl).1, ?_⟩
  rcases H.cases s hs with ⟨hr, a0, a1, b0, b1, -, -⟩ | ⟨a0, a1, b0, b1, -, -⟩
  · obtain ⟨h1, h2⟩ := H.psi_near hs hr a0 a1 b0 b1
    have zK : s.2 ≤ K := (snd_le_rho s).trans hr
    constructor
    · calc _ ≤ h ^ 2 * K ^ 2 * s.2 ^ 2 * s.2 := h1.trans_eq (by ring)
        _ ≤ h ^ 2 * K ^ 2 * K ^ 2 * s.2 := by gcongr
        _ = h ^ 2 * K ^ 4 * s.2 := by ring
        _ ≤ _ := by have := H.pw (n := 4) (by norm_num); gcongr
    · calc _ ≤ h ^ 2 * K ^ 3 * K ^ 2 := h2.trans (by gcongr)
        _ = h ^ 2 * K ^ 5 := by ring
        _ ≤ _ := H.pw (by norm_num)
  · obtain ⟨h1, h2⟩ := H.psi_far hs a0 a1 b0 b1
    obtain ⟨x1, x2, x3, x4⟩ := xy_le hs
    have k := H.pw (n := 2) (by norm_num)
    have hr := rhoS_pos s
    constructor
    · exact h1.trans (by gcongr)
    · calc _ ≤ 1 / 100 * 1 := h2.trans (by gcongr; exact x2.trans x3)
        _ = _ := by norm_num

lemma Hyp.maps (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) : Psi Q T h s ∈ upper := by
  have h1 := (H.psi_small hs).2.1
  have h2 : |(psi Q T h s).2| ≤ _ := (norm_snd_le _).trans h1
  have hz : 0 < s.2 := hs
  change 0 < s.2 + (psi Q T h s).2
  linarith [(abs_le.1 h2).1]

/-- `u - l_u ∘ Ψ` and `v - l_v ∘ Ψ`. -/
def qu (Q T : Plane → ℝ) (h : ℝ) (s : Plane) : ℝ := uu Q T h s + h * Q (Psi Q T h s)
def qv (P Q T : Plane → ℝ) (h : ℝ) (s : Plane) : ℝ := vv T h s + h * P (Psi Q T h s)

lemma q_split {A B : Plane → ℝ} {s : Plane} (hA : DifferentiableAt ℝ A s)
    (hB : DifferentiableAt ℝ B s) (hh : 0 < h) {c : ℝ} (hc : 0 ≤ c) {a0 a1 b0 b1 : ℝ}
    (hA0 : |A s| ≤ a0) (hA1 : ‖fderiv ℝ A s‖ ≤ a1) (hB0 : |B s| ≤ b0) (hB1 : ‖fderiv ℝ B s‖ ≤ b1) :
    DifferentiableAt ℝ (fun s => h * A s - c * B s) s ∧ |h * A s - c * B s| ≤ h * a0 + c * b0 ∧
    ‖fderiv ℝ (fun s => h * A s - c * B s) s‖ ≤ h * a1 + c * b1 := by
  have H := (hA.hasFDerivAt.const_mul h).sub (hB.hasFDerivAt.const_mul c)
  refine ⟨H.differentiableAt, ?_, ?_⟩
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hh]; gcongr
    · rw [abs_mul, abs_of_nonneg hc]; gcongr
  · refine (congrArg norm H.fderiv).le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_smul, Real.norm_of_nonneg hh.le]; gcongr
    · rw [norm_smul, Real.norm_of_nonneg hc]; gcongr

lemma qu_eq : qu Q T h = fun s => h * (Q (s + psi Q T h s) - Q s) - h ^ 3 * NN Q T s := by
  funext s; unfold qu uu Psi; ring
lemma qv_eq : qv P Q T h = fun s => h * (P (s + psi Q T h s) - P s) - h * (T s - P s) := by
  funext s; unfold qv vv Psi; ring

/-- All bounds at one point, in general form. -/
lemma Hyp.q_gen (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) {t0 t1 g0 g1 a b f1 s0 s1 : ℝ}
    (a0 : |T s| ≤ t0) (a1 : ‖fderiv ℝ T s‖ ≤ t1) (b0 : ‖gr Q s‖ ≤ g0)
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ g1) (ha : ‖psi Q T h s‖ ≤ a) (hb : ‖fderiv ℝ (psi Q T h) s‖ ≤ b)
    (hf : ‖fderiv ℝ Q s‖ ≤ f1) (e0 : |T s - P s| ≤ s0) (e1 : ‖fderiv ℝ T s - fderiv ℝ P s‖ ≤ s1) :
    (DifferentiableAt ℝ (qu Q T h) s ∧ DifferentiableAt ℝ (qv P Q T h) s) ∧
    ‖fderiv ℝ Q (Psi Q T h s)‖ ≤ f1 + K * a ∧
    |qu Q T h s| ≤ h * (K * a) + h ^ 3 * (t0 * g0 ^ 2 / 2) ∧
    ‖fderiv ℝ (qu Q T h) s‖ ≤ h * (K * a + (f1 + K * a) * b) + h ^ 3 * (t0 * g0 * g1 + t1 * g0 ^ 2 / 2) ∧
    |qv P Q T h s| ≤ h * (K * a) + h * s0 ∧
    ‖fderiv ℝ (qv P Q T h) s‖ ≤ h * (K * a + (K + K * a) * b) + h * s1 := by
  have hK0 := H.K0
  have hh := H.h0
  obtain ⟨d0, -, -⟩ := H.psi_small hs
  obtain ⟨n0, n1, n2⟩ := NN_bound (H.dT hs) (H.dG s) a0 a1 b0 b1
  obtain ⟨p1, p2, p3, p4⟩ := shift_bound H.Q2 d0 hK0.le H.dQ H.lQ hs (H.maps hs) hf ha hb
  obtain ⟨r1, r2, r3, r4⟩ := shift_bound H.P2 d0 hK0.le H.dP H.lP hs (H.maps hs) (H.dP s hs) ha hb
  have hP : DifferentiableAt ℝ P s := H.P2.differentiable (by norm_num) s
  have hTP : DifferentiableAt ℝ (fun s => T s - P s) s := (H.dT hs).sub hP
  have e1' : ‖fderiv ℝ (fun s => T s - P s) s‖ ≤ s1 := by
    rw [fderiv_fun_sub (H.dT hs) hP]; exact e1
  obtain ⟨u1, u2, u3⟩ := q_split p1 n0 hh (by positivity : 0 ≤ h ^ 3) p2 p4 n1 n2
  obtain ⟨v1, v2, v3⟩ := q_split r1 hTP hh hh.le r2 r4 e0 e1'
  rw [qu_eq, qv_eq]
  exact ⟨⟨u1, v1⟩, p3, u2, u3, v2, v3⟩

/-- The five weighted bounds, at the point `s` that the ray leaves from. -/
def Five (P Q T : Plane → ℝ) (h M : ℝ) (s : Plane) : Prop :=
    |qu Q T h s| ≤ M * h ^ 3 * (s.2 ^ 2 / rho s ^ 2) ∧
    ‖fderiv ℝ (qu Q T h) s‖ ≤ M * h ^ 3 * (s.2 ^ 2 / rho s ^ 3) ∧
    ‖fderiv ℝ (qv P Q T h) s‖ ≤ M * h ^ 3 * (1 / rho s) ∧
    ‖fderiv ℝ Q (Psi Q T h s)‖ * ‖fderiv ℝ (qv P Q T h) s‖ ≤ M * h ^ 3 * (s.2 ^ 2 / rho s ^ 3) ∧
    ‖fderiv ℝ Q (Psi Q T h s)‖ * |qv P Q T h s| ≤ M * h ^ 3 * (s.2 ^ 3 / rho s ^ 4)

lemma Hyp.near_five (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) (hr : rho s ≤ K)
    (a0 : |T s| ≤ K * s.2 ^ 3) (a1 : ‖fderiv ℝ T s‖ ≤ K * s.2 ^ 2) (b0 : ‖gr Q s‖ ≤ K)
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ K) (e0 : |T s - P s| ≤ K * h ^ 2 * s.2 ^ 3)
    (e1 : ‖fderiv ℝ T s - fderiv ℝ P s‖ ≤ K * h ^ 2 * s.2 ^ 2) : Five P Q T h (12 * K ^ 9) s := by
  have hz : 0 < s.2 := hs
  have hh := H.h0
  have hK := H.K1
  have hK0 := H.K0
  have zK : s.2 ≤ K := (snd_le_rho s).trans hr
  have r0 := rhoS_pos s
  obtain ⟨h1, h2⟩ := H.psi_near hs hr a0 a1 b0 b1
  obtain ⟨-, c0, c1, c2, c3, c4⟩ := H.q_gen hs a0 a1 b0 b1 h1 h2 (H.dQ s hs) e0 e1
  have c0' := H.dQ _ (H.maps hs)
  -- `K * a ≤ K`
  have ka : K * (h ^ 2 * K ^ 2 * s.2 ^ 3) ≤ K := by
    calc K * (h ^ 2 * K ^ 2 * s.2 ^ 3) ≤ K * (h ^ 2 * K ^ 2 * K ^ 3) := by gcongr
      _ = K * (h ^ 2 * K ^ 5) := by ring
      _ ≤ K * 1 := by have := H.pw (n := 5) (by norm_num); gcongr; linarith
      _ = K := mul_one K
  have ka2 : (K + K * (h ^ 2 * K ^ 2 * s.2 ^ 3)) * (h ^ 2 * K ^ 3 * s.2 ^ 2)
      ≤ 2 * (h ^ 2 * K ^ 4 * s.2 ^ 2) := by
    calc _ ≤ (K + K) * (h ^ 2 * K ^ 3 * s.2 ^ 2) := by gcongr
      _ = _ := by ring
  have m1 : K ^ 3 * s.2 ^ 3 ≤ K ^ 4 * s.2 ^ 2 := by
    calc K ^ 3 * s.2 ^ 3 = K ^ 3 * s.2 ^ 2 * s.2 := by ring
      _ ≤ K ^ 3 * s.2 ^ 2 * K := by gcongr
      _ = _ := by ring
  have m2 : K ^ 3 * s.2 ^ 2 ≤ K ^ 4 * s.2 ^ 2 := by gcongr; norm_num
  have m3 : K * s.2 ^ 2 ≤ K ^ 4 * s.2 ^ 2 := by
    gcongr; exact le_self_pow₀ hK (by norm_num)
  have m4 : K * s.2 ^ 3 ≤ K ^ 3 * s.2 ^ 3 := by
    gcongr; exact le_self_pow₀ hK (by norm_num)
  have h3 : 0 < h ^ 3 := by positivity
  have d1 : |qu Q T h s| ≤ h ^ 3 * (2 * (K ^ 4 * s.2 ^ 2)) := by
    refine c1.trans ?_
    calc _ = h ^ 3 * (K ^ 3 * s.2 ^ 3 + K ^ 3 * s.2 ^ 3 / 2) := by ring
      _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ K ^ 4 * s.2 ^ 2)]
  have d2 : ‖fderiv ℝ (qu Q T h) s‖ ≤ h ^ 3 * (5 * (K ^ 4 * s.2 ^ 2)) := by
    refine c2.trans ?_
    calc _ ≤ h * (K * (h ^ 2 * K ^ 2 * s.2 ^ 3) + 2 * (h ^ 2 * K ^ 4 * s.2 ^ 2))
          + h ^ 3 * (K * s.2 ^ 3 * K * K + K * s.2 ^ 2 * K ^ 2 / 2) := by gcongr
      _ = h ^ 3 * (K ^ 3 * s.2 ^ 3 + 2 * (K ^ 4 * s.2 ^ 2) + (K ^ 3 * s.2 ^ 3 + K ^ 3 * s.2 ^ 2 / 2)) := by
        ring
      _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ K ^ 4 * s.2 ^ 2)]
  have d3 : |qv P Q T h s| ≤ h ^ 3 * (2 * (K ^ 3 * s.2 ^ 3)) := by
    refine c3.trans ?_
    calc _ = h ^ 3 * (K ^ 3 * s.2 ^ 3 + K * s.2 ^ 3) := by ring
      _ ≤ _ := by gcongr; linarith
  have d4 : ‖fderiv ℝ (qv P Q T h) s‖ ≤ h ^ 3 * (4 * (K ^ 4 * s.2 ^ 2)) := by
    refine c4.trans ?_
    calc _ ≤ h * (K * (h ^ 2 * K ^ 2 * s.2 ^ 3) + 2 * (h ^ 2 * K ^ 4 * s.2 ^ 2))
          + h * (K * h ^ 2 * s.2 ^ 2) := by gcongr
      _ = h ^ 3 * (K ^ 3 * s.2 ^ 3 + 2 * (K ^ 4 * s.2 ^ 2) + K * s.2 ^ 2) := by
        ring
      _ ≤ _ := by gcongr; linarith
  -- the weights are bounded below
  have w (n : ℕ) : 1 ≤ K ^ n / rho s ^ n := (one_le_div (by positivity)).2 (by gcongr)
  have up {m n : ℕ} (hmn : m ≤ n) : K ^ m ≤ K ^ n := by gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ h ^ 3 * (2 * (K ^ 4 * s.2 ^ 2)) * (K ^ 2 / rho s ^ 2) :=
          d1.trans (le_mul_of_one_le_right (by positivity) (w 2))
      _ = 2 * K ^ 6 * h ^ 3 * (s.2 ^ 2 / rho s ^ 2) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ h ^ 3 * (5 * (K ^ 4 * s.2 ^ 2)) * (K ^ 3 / rho s ^ 3) :=
          d2.trans (le_mul_of_one_le_right (by positivity) (w 3))
      _ = 5 * K ^ 7 * h ^ 3 * (s.2 ^ 2 / rho s ^ 3) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ h ^ 3 * (4 * (K ^ 4 * K ^ 2)) * (K ^ 1 / rho s ^ 1) :=
          d4.trans (by
            refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (w 1))
            gcongr)
      _ = 4 * K ^ 7 * h ^ 3 * (1 / rho s) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ K * (h ^ 3 * (4 * (K ^ 4 * s.2 ^ 2))) := by gcongr
      _ ≤ K * (h ^ 3 * (4 * (K ^ 4 * s.2 ^ 2))) * (K ^ 3 / rho s ^ 3) :=
          le_mul_of_one_le_right (by positivity) (w 3)
      _ = 4 * K ^ 8 * h ^ 3 * (s.2 ^ 2 / rho s ^ 3) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ K * (h ^ 3 * (2 * (K ^ 3 * s.2 ^ 3))) := by gcongr
      _ ≤ K * (h ^ 3 * (2 * (K ^ 3 * s.2 ^ 3))) * (K ^ 4 / rho s ^ 4) :=
          le_mul_of_one_le_right (by positivity) (w 4)
      _ = 2 * K ^ 8 * h ^ 3 * (s.2 ^ 3 / rho s ^ 4) := by ring
      _ ≤ _ := by gcongr <;> norm_num

lemma Hyp.far_five (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper)
    (a0 : |T s| ≤ K) (a1 : ‖fderiv ℝ T s‖ ≤ K) (b0 : ‖gr Q s‖ ≤ K * (s.2 ^ 2 / rho s ^ 3))
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ K * (s.2 / rho s ^ 2))
    (e0 : |T s - P s| ≤ K * h ^ 2 * (s.2 / rho s ^ 3))
    (e1 : ‖fderiv ℝ T s - fderiv ℝ P s‖ ≤ K * h ^ 2 * (1 / rho s)) :
    Five P Q T h (12 * K ^ 9) s := by
  have hz : 0 < s.2 := hs
  have hh := H.h0
  have hK := H.K1
  have hK0 := H.K0
  have r0 := rhoS_pos s
  have r1 := one_le_rho s
  obtain ⟨h1, h2⟩ := H.psi_far hs a0 a1 b0 b1
  have hf : ‖fderiv ℝ Q s‖ ≤ 2 * (K * (s.2 ^ 2 / rho s ^ 3)) :=
    opn ((norm_fst_le (gr Q s)).trans b0) ((norm_snd_le (gr Q s)).trans b0)
  obtain ⟨-, c0, c1, c2, c3, c4⟩ := H.q_gen hs a0 a1 b0 b1 h1 h2 hf e0 e1
  obtain ⟨x1, x2, x3, x4⟩ := xy_le hs
  have w0 : s.2 / rho s ^ 3 ≤ s.2 / rho s ^ 2 := by gcongr; norm_num
  have w1 : s.2 ^ 2 / rho s ^ 3 ≤ s.2 ^ 2 / rho s ^ 2 := by gcongr; norm_num
  have w2 : s.2 ^ 2 / rho s ^ 3 * (1 / rho s) ≤ s.2 ^ 2 / rho s ^ 3 * 1 := by gcongr
  have w3 : s.2 ^ 2 / rho s ^ 3 * (s.2 / rho s ^ 2) ≤ s.2 ^ 3 / rho s ^ 4 := by
    calc _ = s.2 ^ 3 / rho s ^ 4 * (1 / rho s) := by field_simp
      _ ≤ s.2 ^ 3 / rho s ^ 4 * 1 := by gcongr
      _ = _ := mul_one _
  have hy' : 0 ≤ s.2 / rho s ^ 3 := by positivity
  unfold Five
  generalize s.2 ^ 2 / rho s ^ 3 = x at *
  generalize s.2 / rho s ^ 3 = y' at *
  generalize s.2 / rho s ^ 2 = y at *
  have hr0 : 0 < 1 / rho s := by positivity
  generalize 1 / rho s = r at *
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans b0) hK0
  have hy0 : 0 ≤ y := hx0.trans x1
  have k2 := H.pw (n := 2) (by norm_num)
  have h3 : 0 < h ^ 3 := by positivity
  have ka : 2 * (K * x) + K * (h ^ 2 * K ^ 2 * x) ≤ 3 * (K * x) := by
    have : K * (h ^ 2 * K ^ 2 * x) ≤ K * (1 / 100 * x) := by gcongr
    linarith [(by positivity : 0 ≤ K * x)]
  have ka' : K + K * (h ^ 2 * K ^ 2 * x) ≤ 2 * K := by
    have : K * (h ^ 2 * K ^ 2 * x) ≤ K * (1 / 100 * 1) := by
      gcongr; linarith
    linarith
  have m1 : K ^ 3 * x * x ≤ K ^ 3 * x * 1 := by gcongr; linarith
  have m2 : K ^ 3 * x * y ≤ K ^ 3 * x * 1 := by gcongr; linarith
  have m3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have d1 : |qu Q T h s| ≤ h ^ 3 * (2 * (K ^ 3 * x)) := by
    refine c1.trans ?_
    calc _ = h ^ 3 * (K ^ 3 * x + K ^ 3 * x * x / 2) := by ring
      _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ K ^ 3 * x)]
  have d2 : ‖fderiv ℝ (qu Q T h) s‖ ≤ h ^ 3 * (6 * (K ^ 3 * x)) := by
    refine c2.trans ?_
    calc _ ≤ h * (K * (h ^ 2 * K ^ 2 * x) + 3 * (K * x) * (h ^ 2 * K ^ 2 * y))
          + h ^ 3 * (K * (K * x) * (K * y) + K * (K * x) ^ 2 / 2) := by gcongr
      _ = h ^ 3 * (K ^ 3 * x + 4 * (K ^ 3 * x * y) + K ^ 3 * x * x / 2) := by
        ring
      _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ K ^ 3 * x)]
  have d3 : |qv P Q T h s| ≤ h ^ 3 * (2 * (K ^ 3 * y)) := by
    refine c3.trans ?_
    calc _ = h ^ 3 * (K ^ 3 * x + K * y') := by ring
      _ ≤ h ^ 3 * (K ^ 3 * y + K ^ 3 * y) := by gcongr
      _ = _ := by ring
  have d4 : ‖fderiv ℝ (qv P Q T h) s‖ ≤ h ^ 3 * (4 * (K ^ 3 * r)) := by
    refine c4.trans ?_
    calc _ ≤ h * (K * (h ^ 2 * K ^ 2 * x) + 2 * K * (h ^ 2 * K ^ 2 * y))
          + h * (K * h ^ 2 * r) := by gcongr
      _ = h ^ 3 * (K ^ 3 * x + 2 * (K ^ 3 * y) + K * r) := by
        ring
      _ ≤ h ^ 3 * (K ^ 3 * r + 2 * (K ^ 3 * r) + K ^ 3 * r) := by gcongr; exact x1.trans x2
      _ = _ := by ring
  have c0' := c0.trans ka
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ h ^ 3 * (2 * (K ^ 3 * (s.2 ^ 2 / rho s ^ 2))) := d1.trans (by gcongr)
      _ = 2 * K ^ 3 * h ^ 3 * (s.2 ^ 2 / rho s ^ 2) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ 6 * K ^ 3 * h ^ 3 * x := d2.trans_eq (by ring)
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ 4 * K ^ 3 * h ^ 3 * r := d4.trans_eq (by ring)
      _ ≤ _ := by gcongr <;> norm_num
  · calc _ ≤ 3 * (K * x) * (h ^ 3 * (4 * (K ^ 3 * r))) := by gcongr
      _ = 12 * K ^ 4 * h ^ 3 * (x * r) := by ring
      _ ≤ 12 * K ^ 9 * h ^ 3 * x := by rw [mul_one] at w2; gcongr; norm_num
  · calc _ ≤ 3 * (K * x) * (h ^ 3 * (2 * (K ^ 3 * y))) := by gcongr
      _ = 6 * K ^ 4 * h ^ 3 * (x * y) := by ring
      _ ≤ _ := by gcongr <;> norm_num

theorem Hyp.five (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) : Five P Q T h (12 * K ^ 9) s := by
  rcases H.cases s hs with ⟨hr, a0, a1, b0, b1, e0, e1⟩ | ⟨a0, a1, b0, b1, e0, e1⟩
  · exact H.near_five hs hr a0 a1 b0 b1 e0 e1
  · exact H.far_five hs a0 a1 b0 b1 e0 e1

end Ray
end CleanHRT
