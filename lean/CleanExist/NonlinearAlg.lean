import CleanExist.WienerDefs
import CleanExist.NonlinearConv

/-!
# The convolution algebra on `𝒜`, the map `lam`, and Hermitian elements
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction ComplexConjugate

noncomputable section
namespace CleanHRT

/-- The product on `𝒜`. -/
def cv : AA →L[ℂ] AA →L[ℂ] AA := Conv.cvL EE

theorem coe_cv (a b : AA) : cv a b =ᵐ[volume] Conv.cfun (a : ℝ → EE) b := Conv.coe_cL a b

/-- Evaluation at height `z`. -/
abbrev ev (z : HL) : EE →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ z

theorem lam_eq (a : AA) {s : Plane} (h : 0 < s.2) :
    lam a s = ∫ k : ℝ, Complex.exp (Complex.I * k * s.1) * ev ⟨s.2, h⟩ (a k) := by
  rw [lam, dite_eq_left h]; rfl

theorem norm_char (k y : ℝ) : ‖Complex.exp (Complex.I * k * y)‖ = 1 := by
  have : Complex.I * k * y = ((k * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem lam_integrable (a : AA) (y : ℝ) (z : HL) :
    Integrable fun k : ℝ => Complex.exp (Complex.I * k * y) * ev z (a k) := by
  refine ((ev z).integrable_comp (L1.integrable_coeFn a)).bdd_mul (c := 1)
    (by fun_prop) (ae_of_all _ fun k => (norm_char k y).le)

theorem lam_add (a b : AA) (s : Plane) : lam (a + b) s = lam a s + lam b s := by
  by_cases h : 0 < s.2
  · rw [lam_eq _ h, lam_eq _ h, lam_eq _ h, ← integral_add (lam_integrable a _ _)
      (lam_integrable b _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add a b] with k hk
    rw [hk, Pi.add_apply, map_add, mul_add]
  · simp [lam, h]

theorem lam_smul (c : ℂ) (a : AA) (s : Plane) : lam (c • a) s = c * lam a s := by
  by_cases h : 0 < s.2
  · rw [lam_eq _ h, lam_eq _ h, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c a] with k hk
    rw [hk, Pi.smul_apply, map_smul, smul_eq_mul]; ring
  · simp [lam, h]

theorem lam_neg (a : AA) (s : Plane) : lam (-a) s = -lam a s := by
  rw [← neg_one_smul ℂ a, lam_smul]; ring

theorem lam_sub (a b : AA) (s : Plane) : lam (a - b) s = lam a s - lam b s := by
  rw [sub_eq_add_neg, lam_add, lam_neg]; ring

theorem lam_zero (s : Plane) : lam 0 s = 0 := by
  rw [← zero_smul ℂ (0 : AA), lam_smul, zero_mul]

theorem lam_cv (a b : AA) (s : Plane) : lam (cv a b) s = lam a s * lam b s := by
  by_cases h : 0 < s.2
  · rw [lam_eq _ h, lam_eq _ h, lam_eq _ h]
    exact Conv.integral_char (ev ⟨s.2, h⟩) (fun _ _ => rfl) s.1 a b
  · simp [lam, h]

theorem norm_lam_le (a : AA) (s : Plane) : ‖lam a s‖ ≤ ‖a‖ := by
  by_cases h : 0 < s.2
  · rw [lam_eq _ h, L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (lam_integrable a _ _).norm (L1.integrable_coeFn a).norm fun k => ?_)
    simp only [norm_mul, norm_char, one_mul]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  · simp [lam, h]

/-! ### Hermitian elements -/

theorem isHerm_iff (a : AA) :
    IsHerm a ↔ (fun k : ℝ => a (-k)) =ᵐ[volume] fun k => star (a k) := by
  refine eventually_congr (Eventually.of_forall fun k => ?_)
  exact ⟨fun h => BoundedContinuousFunction.ext h, fun h z => congrArg (fun f : EE => f z) h⟩

theorem ae_neg {p : ℝ → Prop} (h : ∀ᵐ k : ℝ, p k) : ∀ᵐ k : ℝ, p (-k) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

theorem IsHerm.add {a b : AA} (ha : IsHerm a) (hb : IsHerm b) : IsHerm (a + b) := by
  rw [isHerm_iff] at *
  filter_upwards [ha, hb, Lp.coeFn_add a b, ae_neg (Lp.coeFn_add a b)] with k h1 h2 h3 h4
  rw [h4, h3, Pi.add_apply, Pi.add_apply, h1, h2, star_add]

theorem IsHerm.smul {a : AA} (ha : IsHerm a) (c : ℝ) : IsHerm ((c : ℂ) • a) := by
  filter_upwards [ha, Lp.coeFn_smul (c : ℂ) a, ae_neg (Lp.coeFn_smul (c : ℂ) a)] with k h1 h3 h4 z
  rw [h4, h3, Pi.smul_apply, Pi.smul_apply, smul_apply, smul_apply, h1, smul_eq_mul,
    smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem IsHerm.neg {a : AA} (ha : IsHerm a) : IsHerm (-a) := by
  have := ha.smul (-1); simpa using this

theorem IsHerm.sub {a b : AA} (ha : IsHerm a) (hb : IsHerm b) : IsHerm (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem isHerm_zero : IsHerm 0 := by
  rw [isHerm_iff]
  filter_upwards [Lp.coeFn_zero EE 1 (volume : Measure ℝ),
    ae_neg (Lp.coeFn_zero EE 1 (volume : Measure ℝ))] with k h1 h2
  rw [h1, h2]; simp

theorem IsHerm.cv {a b : AA} (ha : IsHerm a) (hb : IsHerm b) : IsHerm (cv a b) := by
  rw [isHerm_iff] at ha hb
  have ia := L1.integrable_coeFn a
  have ib := L1.integrable_coeFn b
  filter_upwards [coe_cv a b, ae_neg (coe_cv a b), Conv.ae_exists ia ib,
    ae_neg (Conv.ae_exists ia ib)] with k h1 h2 h3 h4 z
  rw [h1, h2, Conv.cfun_apply, Conv.cfun_apply]
  change ev z _ = conj (ev z _)
  rw [← (ev z).integral_comp_comm h3, ← (ev z).integral_comp_comm h4, ← integral_conj,
    ← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [ha, (quasiMeasurePreserving_sub_left_of_right_invariant
    (volume : Measure ℝ) k).ae hb] with t h5 h6
  have : -k - -t = -(k - t) := by ring
  rw [this, h5, h6]
  exact (map_mul (starRingEnd ℂ) _ _).symm

theorem isClosed_herm : IsClosed {a : AA | IsHerm a} := by
  have hR := (Lp.isometry_compMeasurePreserving (E := EE) (p := 1)
    (Measure.measurePreserving_neg (volume : Measure ℝ))).continuous
  have hS := ((starL' ℝ : EE ≃L[ℝ] EE).toContinuousLinearMap.compLpL 1
    (volume : Measure ℝ)).continuous
  convert isClosed_eq hR hS using 1
  ext a
  rw [mem_ofPred_eq, mem_ofPred_eq, isHerm_iff, Lp.ext_iff]
  have h1 := Lp.coeFn_compMeasurePreserving a (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h2 := ((starL' ℝ : EE ≃L[ℝ] EE).toContinuousLinearMap).coeFn_compLpL (p := 1) a
  exact ⟨fun h => h1.trans (h.trans h2.symm), fun h => h1.symm.trans (h.trans h2)⟩

end CleanHRT
