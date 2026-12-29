import CleanExist.WienerDefs

/-!
# The one-frequency solver as operators on `EE = C_b((0,∞))`

For `κ > 0` and `F(t) = g(t)/(1+t)`: `P κ g = (1+z) sol κ F`, `Q κ g = (1+z) dsol κ F`,
`W κ g = (1+z) dsol κ F / z`, and `M g = g/(1+z)`.
-/

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

noncomputable section
namespace CleanHRT.LinS

/-- The source `g(t)/(1+t)`, extended by zero. -/
def src (g : EE) (t : ℝ) : ℂ := if h : 0 < t then g ⟨t, h⟩ / (1 + t : ℝ) else 0

theorem src_pos (g : EE) {t : ℝ} (h : 0 < t) : src g t = g ⟨t, h⟩ / (1 + t : ℝ) := dite_eq_left h

theorem src_cont (g : EE) : ContinuousOn (src g) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Ioi (0 : ℝ)).domRestrict (src g) = fun t : HL => g t / (1 + (t : ℝ) : ℝ) := by
    funext t; exact src_pos g t.2
  rw [this]
  refine g.continuous.div (by fun_prop) fun t => ?_
  have := t.2
  exact_mod_cast (by have : 0 < (t : ℝ) := t.2; positivity : (1 + (t : ℝ)) ≠ 0)

theorem src_bound (g : EE) (t : ℝ) (h : t > 0) : ‖src g t‖ ≤ ‖g‖ / (1 + t) := by
  rw [src_pos g h, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact g.norm_coe_le_norm _

theorem src_add (g h : EE) : src (g + h) = fun t => 1 * src g t + src h t := by
  funext t
  by_cases ht : 0 < t
  · simp [src, ht, add_div]
  · simp [src, ht]

theorem src_smul (c : ℂ) (g : EE) : src (c • g) = fun t => c * src g t + src 0 t := by
  funext t
  by_cases ht : 0 < t
  · simp [src, ht, mul_div_assoc]
  · simp [src, ht]

theorem src_star (g : EE) (t : ℝ) : src (star g) t = (starRingEnd ℂ) (src g t) := by
  by_cases ht : 0 < t
  · simp [src, ht]
  · simp [src, ht]

/-! ### Elementary facts on `sol` from its definition -/

theorem I0_congr {κ z : ℝ} {F G : ℝ → ℂ} (h : ∀ t > 0, F t = G t) :
    Ode.I0 κ F z = Ode.I0 κ G z :=
  setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [h t ht.1]

theorem I1_congr {κ z : ℝ} (hz : 0 < z) {F G : ℝ → ℂ} (h : ∀ t > 0, F t = G t) :
    Ode.I1 κ F z = Ode.I1 κ G z :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [h t (hz.trans ht)]

theorem sol_congr {κ z : ℝ} (hz : 0 < z) {F G : ℝ → ℂ} (h : ∀ t > 0, F t = G t) :
    Ode.sol κ F z = Ode.sol κ G z := by
  rw [Ode.sol, Ode.sol, I0_congr h, I1_congr hz h]

theorem dsol_congr {κ z : ℝ} (hz : 0 < z) {F G : ℝ → ℂ} (h : ∀ t > 0, F t = G t) :
    Ode.dsol κ F z = Ode.dsol κ G z := by
  rw [Ode.dsol, Ode.dsol, I0_congr h, I1_congr hz h]

theorem I0_conj (κ z : ℝ) (F : ℝ → ℂ) :
    Ode.I0 κ (fun t => (starRingEnd ℂ) (F t)) z = (starRingEnd ℂ) (Ode.I0 κ F z) := by
  rw [Ode.I0, Ode.I0, ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal]

theorem I1_conj (κ z : ℝ) (F : ℝ → ℂ) :
    Ode.I1 κ (fun t => (starRingEnd ℂ) (F t)) z = (starRingEnd ℂ) (Ode.I1 κ F z) := by
  rw [Ode.I1, Ode.I1, ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal]

theorem sol_conj (κ z : ℝ) (F : ℝ → ℂ) :
    Ode.sol κ (fun t => (starRingEnd ℂ) (F t)) z = (starRingEnd ℂ) (Ode.sol κ F z) := by
  rw [Ode.sol, Ode.sol, I0_conj, I1_conj]
  simp only [map_div₀, map_neg, map_add, map_mul, map_pow, Complex.conj_ofReal]

theorem dsol_conj (κ z : ℝ) (F : ℝ → ℂ) :
    Ode.dsol κ (fun t => (starRingEnd ℂ) (F t)) z = (starRingEnd ℂ) (Ode.dsol κ F z) := by
  rw [Ode.dsol, Ode.dsol, I0_conj, I1_conj]
  simp only [map_div₀, map_neg, map_add, map_mul, map_pow, Complex.conj_ofReal]

theorem src_zero : src 0 = fun _ => 0 := by
  funext t; by_cases ht : 0 < t <;> simp [src, ht]

theorem sol_src_zero (κ z : ℝ) : Ode.sol κ (src 0) z = 0 := by
  simp [src_zero, Ode.sol, Ode.I0, Ode.I1]

theorem dsol_src_zero (κ z : ℝ) : Ode.dsol κ (src 0) z = 0 := by
  simp [src_zero, Ode.dsol, Ode.I0, Ode.I1]

section lin
variable (hL : Ode.Linear) {κ : ℝ} (hκ : 0 < κ) {z : ℝ} (hz : 0 < z)
include hL hκ hz

theorem lin_add (g h : EE) : Ode.sol κ (src (g + h)) z = Ode.sol κ (src g) z + Ode.sol κ (src h) z ∧
    Ode.dsol κ (src (g + h)) z = Ode.dsol κ (src g) z + Ode.dsol κ (src h) z := by
  have hb : ∀ u : EE, ‖u‖ ≤ max ‖g‖ ‖h‖ → ∀ t > 0, ‖src u t‖ ≤ max ‖g‖ ‖h‖ / (1 + t) :=
    fun u hu t ht => (src_bound u t ht).trans (by gcongr)
  have := hL κ hκ (src g) (src h) (max ‖g‖ ‖h‖) (src_cont g) (src_cont h)
    (hb g (le_max_left _ _)) (hb h (le_max_right _ _)) 1 z hz
  rw [src_add]
  simpa only [one_mul] using this

theorem lin_smul (c : ℂ) (g : EE) : Ode.sol κ (src (c • g)) z = c * Ode.sol κ (src g) z ∧
    Ode.dsol κ (src (c • g)) z = c * Ode.dsol κ (src g) z := by
  have := hL κ hκ (src g) (src 0) ‖g‖ (src_cont g) (src_cont 0)
    (src_bound g) (fun t ht => (src_bound 0 t ht).trans (by gcongr; simp)) c z hz
  rw [src_smul]
  simpa only [sol_src_zero, dsol_src_zero, add_zero] using this
end lin

/-! ### Building operators on `EE` -/

/-- A pointwise formula that is linear, continuous and bounded defines an operator. -/
theorem exists_op (Φ : EE → ℝ → ℂ) (N : ℝ) (hN : 0 ≤ N)
    (hc : ∀ g, ContinuousOn (Φ g) (Ioi 0)) (hb : ∀ g, ∀ z > 0, ‖Φ g z‖ ≤ N * ‖g‖)
    (ha : ∀ g h, ∀ z > 0, Φ (g + h) z = Φ g z + Φ h z)
    (hs : ∀ (c : ℂ) g, ∀ z > 0, Φ (c • g) z = c * Φ g z) :
    ∃ T : EE →L[ℂ] EE, ‖T‖ ≤ N ∧ ∀ g (z : HL), T g z = Φ g z := by
  let f : EE → EE := fun g => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : HL => Φ g z) (continuousOn_iff_continuous_domRestrict.1 (hc g)) (N * ‖g‖)
    (fun z => hb g z z.2)
  let L : EE →ₗ[ℂ] EE :=
    { toFun := f
      map_add' := fun g h => BoundedContinuousFunction.ext fun z => ha g h z z.2
      map_smul' := fun c g => BoundedContinuousFunction.ext fun z => hs c g z z.2 }
  have hLb : ∀ g, ‖L g‖ ≤ N * ‖g‖ := fun g =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) (fun z : HL => hb g z z.2)
  exact ⟨L.mkContinuous N hLb, L.mkContinuous_norm_le hN hLb, fun g z => rfl⟩

/-- Pointwise bounds bound the operator norm. -/
theorem opNorm_le (T : EE →L[ℂ] EE) (N : ℝ) (hN : 0 ≤ N)
    (h : ∀ g (z : HL), ‖T g z‖ ≤ N * ‖g‖) : ‖T‖ ≤ N :=
  T.opNorm_le_bound hN fun g =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => h g z

theorem one_add_ne (z : HL) : ((1 + (z : ℝ) : ℝ) : ℂ) ≠ 0 := by
  have : 0 < (z : ℝ) := z.2
  exact_mod_cast (by positivity : (1 + (z : ℝ)) ≠ 0)

/-- Division by `1 + z`. -/
theorem exists_M : ∃ M : EE →L[ℂ] EE, ‖M‖ ≤ 1 ∧ ∀ g (z : HL), M g z = g z / (1 + z : ℝ) := by
  obtain ⟨M, h1, h2⟩ := exists_op src 1 zero_le_one src_cont
    (fun g z hz => (src_bound g z hz).trans (by
      rw [one_mul]; exact div_le_self (norm_nonneg _) (by linarith)))
    (fun g h z hz => by simp [src_add]) (fun c g z hz => by simp [src_smul, src_zero])
  exact ⟨M, h1, fun g z => (h2 g z).trans (src_pos g z.2)⟩

/-- The three operators at one frequency. -/
structure OpsAt (C κ : ℝ) (P Q W : EE →L[ℂ] EE) : Prop where
  P_apply : ∀ g (z : HL), P g z = ((1 + z : ℝ) : ℂ) * Ode.sol κ (src g) z
  Q_apply : ∀ g (z : HL), Q g z = ((1 + z : ℝ) : ℂ) * Ode.dsol κ (src g) z
  W_apply : ∀ g (z : HL), W g z = ((1 + z : ℝ) : ℂ) * (Ode.dsol κ (src g) z / ((z : ℝ) : ℂ))
  P_norm : ‖P‖ ≤ C / κ ^ 2
  Q_norm : ‖Q‖ ≤ C / κ
  W_norm : ‖W‖ ≤ C

theorem exists_ops (hD : Ode.Deriv) (hL : Ode.Linear) {C : ℝ} (hC : 0 < C)
    (hB : ∀ κ > 0, ∀ F : ℝ → ℂ, ∀ B, ContinuousOn F (Ioi 0) →
      (∀ t > 0, ‖F t‖ ≤ B / (1 + t)) → ∀ z > 0,
      ‖Ode.sol κ F z‖ ≤ C * B * z ∧ κ * ‖Ode.sol κ F z‖ ≤ C * B ∧
      (1 + z) * (κ ^ 2 * ‖Ode.sol κ F z‖) ≤ C * B ∧
      ‖Ode.dsol κ F z‖ ≤ C * B ∧ (1 + z) * (κ * ‖Ode.dsol κ F z‖) ≤ C * B ∧
      (1 + z) * (‖Ode.dsol κ F z‖ / z) ≤ C * B ∧ (1 + z) * ‖Ode.ddsol κ F z‖ ≤ C * B)
    {κ : ℝ} (hκ : 0 < κ) : ∃ P Q W : EE →L[ℂ] EE, OpsAt C κ P Q W := by
  have hs : ∀ g, ContinuousOn (Ode.sol κ (src g)) (Ioi 0) := fun g z hz =>
    (hD κ hκ _ _ (src_cont g) (src_bound g) z hz).1.continuousAt.continuousWithinAt
  have hd : ∀ g, ContinuousOn (Ode.dsol κ (src g)) (Ioi 0) := fun g z hz =>
    (hD κ hκ _ _ (src_cont g) (src_bound g) z hz).2.continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z : ℝ => ((1 + z : ℝ) : ℂ)) (Ioi 0) := by fun_prop
  have hn : ∀ z : ℝ, 0 < z → ‖((1 + z : ℝ) : ℂ)‖ = 1 + z := fun z hz => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨P, hP, hP'⟩ := exists_op (fun g z => ((1 + z : ℝ) : ℂ) * Ode.sol κ (src g) z) (C / κ ^ 2)
    (by positivity) (fun g => hw.mul (hs g))
    (fun g z hz => by
      have := (hB κ hκ _ _ (src_cont g) (src_bound g) z hz).2.2.1
      rw [norm_mul, hn z hz, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith)
    (fun g h z hz => by rw [(lin_add hL hκ hz g h).1]; ring)
    (fun c g z hz => by rw [(lin_smul hL hκ hz c g).1]; ring)
  obtain ⟨Q, hQ, hQ'⟩ := exists_op (fun g z => ((1 + z : ℝ) : ℂ) * Ode.dsol κ (src g) z) (C / κ)
    (by positivity) (fun g => hw.mul (hd g))
    (fun g z hz => by
      have := (hB κ hκ _ _ (src_cont g) (src_bound g) z hz).2.2.2.2.1
      rw [norm_mul, hn z hz, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith)
    (fun g h z hz => by rw [(lin_add hL hκ hz g h).2]; ring)
    (fun c g z hz => by rw [(lin_smul hL hκ hz c g).2]; ring)
  obtain ⟨W, hW, hW'⟩ := exists_op
    (fun g z => ((1 + z : ℝ) : ℂ) * (Ode.dsol κ (src g) z / ((z : ℝ) : ℂ))) C
    hC.le (fun g => hw.mul ((hd g).div (by fun_prop) fun z hz => by
      exact_mod_cast (ne_of_gt hz)))
    (fun g z hz => by
      have := (hB κ hκ _ _ (src_cont g) (src_bound g) z hz).2.2.2.2.2.1
      rwa [norm_mul, hn z hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le])
    (fun g h z hz => by rw [(lin_add hL hκ hz g h).2]; ring)
    (fun c g z hz => by rw [(lin_smul hL hκ hz c g).2]; ring)
  exact ⟨P, Q, W, hP', hQ', hW', hP, hQ, hW⟩

namespace OpsAt
variable {C κ l : ℝ} {P Q W P' Q' W' : EE →L[ℂ] EE}

/-- `P l g` as a source is `sol l (src g)`. -/
theorem src_P (h : OpsAt C l P Q W) (g : EE) : ∀ t > 0, src (P g) t = Ode.sol l (src g) t := by
  intro t ht
  rw [src_pos _ ht, h.P_apply]
  exact mul_div_cancel_left₀ _ (one_add_ne ⟨t, ht⟩)

theorem resolvent (hR : Ode.Resolvent) (hκ : 0 < κ) (hl : 0 < l)
    (h : OpsAt C κ P Q W) (h' : OpsAt C l P' Q' W') :
    P - P' = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) • P.comp P' ∧
    Q - Q' = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) • Q.comp P' ∧
    W - W' = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) • W.comp P' := by
  have key := fun (g : EE) (z : HL) => hR κ hκ l hl _ _ (src_cont g) (src_bound g) z z.2
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun g => BoundedContinuousFunction.ext fun z => ?_
    change P g z - P' g z = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) * P (P' g) z
    rw [h.P_apply, h'.P_apply, h.P_apply, sol_congr z.2 (h'.src_P g), ← mul_sub, (key g z).1]
    ring
  · refine ContinuousLinearMap.ext fun g => BoundedContinuousFunction.ext fun z => ?_
    change Q g z - Q' g z = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) * Q (P' g) z
    rw [h.Q_apply, h'.Q_apply, h.Q_apply, dsol_congr z.2 (h'.src_P g), ← mul_sub, (key g z).2]
    ring
  · refine ContinuousLinearMap.ext fun g => BoundedContinuousFunction.ext fun z => ?_
    change W g z - W' g z = ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) * W (P' g) z
    rw [h.W_apply, h'.W_apply, h.W_apply, dsol_congr z.2 (h'.src_P g), ← mul_sub, ← sub_div,
      (key g z).2]
    ring

theorem star_comm (h : OpsAt C κ P Q W) (g : EE) :
    P (star g) = star (P g) ∧ Q (star g) = star (Q g) ∧ W (star g) = star (W g) := by
  have e : src (star g) = fun t => (starRingEnd ℂ) (src g t) := funext (src_star g)
  refine ⟨?_, ?_, ?_⟩
  · refine BoundedContinuousFunction.ext fun z => ?_
    rw [BoundedContinuousFunction.star_apply, h.P_apply, h.P_apply, e, sol_conj]
    simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
  · refine BoundedContinuousFunction.ext fun z => ?_
    rw [BoundedContinuousFunction.star_apply, h.Q_apply, h.Q_apply, e, dsol_conj]
    simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
  · refine BoundedContinuousFunction.ext fun z => ?_
    rw [BoundedContinuousFunction.star_apply, h.W_apply, h.W_apply, e, dsol_conj]
    simp only [RCLike.star_def, map_mul, map_div₀, Complex.conj_ofReal]

end OpsAt

end CleanHRT.LinS
