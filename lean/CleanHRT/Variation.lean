import CleanHRT.Shear

/-!
# First variation of the area

`hasDerivAt_area`: for a `C²` spacelike patch and a smooth deformation `ψ` with compact support in
it, the area is differentiable and its derivative is the integral of the pointwise derivative.
`isExtremal_null`: a `C²` graph `u = f, v = 0` with zero expansion is extremal in the sense of
`IsExtremal`, that is, against all four components of the deformation.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- Flat Gram entry of `φ + εψ`; `p i = ∂_i φ`, `q i = ∂_i ψ`. -/
def mE (p q : Fin 2 → Bulk) (ε : ℝ) (i j : Fin 2) : ℝ := mink (p i + ε • q i) (p j + ε • q j)

/-- Its `ε`-derivative. -/
def mE' (p q : Fin 2 → Bulk) (ε : ℝ) (i j : Fin 2) : ℝ :=
  mink (q i) (p j + ε • q j) + mink (p i + ε • q i) (q j)

def dN (p q : Fin 2 → Bulk) (ε : ℝ) : ℝ := mE p q ε 0 0 * mE p q ε 1 1 - mE p q ε 0 1 ^ 2

def dN' (p q : Fin 2 → Bulk) (ε : ℝ) : ℝ :=
  mE' p q ε 0 0 * mE p q ε 1 1 + mE p q ε 0 0 * mE' p q ε 1 1 - 2 * mE p q ε 0 1 * mE' p q ε 0 1

/-- `ε`-derivative of the area element; `z, ζ` are the `z`-components of `φ, ψ`. -/
def dA' (p q : Fin 2 → Bulk) (z ζ ε : ℝ) : ℝ :=
  dN' p q ε / (2 * √(dN p q ε)) / (z + ε * ζ) ^ 2 - 2 * ζ * √(dN p q ε) / (z + ε * ζ) ^ 3

lemma mE_hasDerivAt (p q : Fin 2 → Bulk) (i j : Fin 2) (ε : ℝ) :
    HasDerivAt (fun ε => mE p q ε i j) (mE' p q ε i j) ε := by
  have h : ∀ i μ, HasDerivAt (fun ε : ℝ => (p i + ε • q i) μ) (q i μ) ε := fun i μ => by
    simpa using ((hasDerivAt_id ε).mul_const (q i μ)).const_add (p i μ)
  have := ((((h i 0).mul (h j 0)).neg.add ((h i 1).mul (h j 1))).add
    ((h i 2).mul (h j 2))).add ((h i 3).mul (h j 3))
  refine this.congr_deriv ?_
  simp only [mE', mink]; ring

lemma dN_hasDerivAt (p q : Fin 2 → Bulk) (ε : ℝ) : HasDerivAt (dN p q) (dN' p q ε) ε := by
  have := ((mE_hasDerivAt p q 0 0 ε).mul (mE_hasDerivAt p q 1 1 ε)).sub
    ((mE_hasDerivAt p q 0 1 ε).pow 2)
  refine this.congr_deriv ?_
  simp only [dN']; push_cast; ring

lemma dA_hasDerivAt (p q : Fin 2 → Bulk) (z ζ ε : ℝ) (hN : 0 < dN p q ε) (hw : 0 < z + ε * ζ) :
    HasDerivAt (fun ε => √(dN p q ε) / (z + ε * ζ) ^ 2) (dA' p q z ζ ε) ε := by
  have h1 := (dN_hasDerivAt p q ε).sqrt hN.ne'
  have h2 : HasDerivAt (fun ε => (z + ε * ζ) ^ 2) (2 * (z + ε * ζ) * ζ) ε := by
    have := ((((hasDerivAt_id ε).mul_const ζ).const_add z).fun_pow 2)
    simpa using this
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  have := hw.ne'
  have := (Real.sqrt_pos.2 hN).ne'
  unfold dA'
  field_simp

lemma areaDensity_add_smul {φ ψ : Plane → Bulk} {s : Plane} (hφ : DifferentiableAt ℝ φ s)
    (hψ : DifferentiableAt ℝ ψ s) (ε : ℝ) (hw : 0 < φ s 3 + ε * ψ s 3) :
    areaDensity (fun s' => φ s' + ε • ψ s') s
      = √(dN (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i)) ε)
        / (φ s 3 + ε * ψ s 3) ^ 2 := by
  have hd : ∀ w, fderiv ℝ (fun s' => φ s' + ε • ψ s') s w = fderiv ℝ φ s w + ε • fderiv ℝ ψ s w :=
    fun w => by rw [(hφ.hasFDerivAt.fun_add (hψ.hasFDerivAt.fun_const_smul ε)).fderiv]; rfl
  have h2 : (0:ℝ) < (φ s 3 + ε * ψ s 3) ^ 2 := by positivity
  have e3 : (φ s + ε • ψ s) 3 = φ s 3 + ε * ψ s 3 := by simp
  simp only [areaDensity, gram, hd, adsInner, e3]
  rw [div_mul_div_comm, div_pow, ← pow_two, ← sub_div, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq h2.le]
  rfl

/-- **First variation formula.** -/
theorem hasDerivAt_area {φ ψ : Plane → Bulk} {D : Set Plane} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) (hz : ∀ s ∈ D, 0 < φ s 3)
    (hN : ∀ s ∈ D, 0 < dN (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i)) 0)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D) :
    HasDerivAt (fun ε : ℝ => ∫ s, (areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s))
      (∫ s, dA' (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i))
        (φ s 3) (ψ s 3) 0) 0 := by
  set p : Plane → Fin 2 → Bulk := fun s i => fderiv ℝ φ s (pbasis i) with hp
  set q : Plane → Fin 2 → Bulk := fun s i => fderiv ℝ ψ s (pbasis i) with hq
  set K := tsupport ψ with hK
  have hKc : IsCompact K := hc
  have dφ : ∀ s ∈ D, DifferentiableAt ℝ φ s := fun s hs =>
    (hφ.contDiffAt (hD.mem_nhds hs)).differentiableAt (by norm_num)
  have dψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  -- continuity of all ingredients on `ℝ × D`
  have cp : ∀ i μ, ContinuousOn (fun x : ℝ × Plane => p x.2 i μ) (univ ×ˢ D) := fun i μ => by
    have h1 : ContinuousOn (fun s => fderiv ℝ φ s (pbasis i) μ) D :=
      (continuous_apply μ).comp_continuousOn
        ((hφ.continuousOn_fderiv_of_isOpen hD (by norm_num)).clm_apply continuousOn_const)
    exact h1.comp continuousOn_snd fun x hx => hx.2
  have cq : ∀ i μ, Continuous (fun x : ℝ × Plane => q x.2 i μ) := fun i μ => by
    have h1 : Continuous (fun s => fderiv ℝ ψ s (pbasis i) μ) :=
      (continuous_apply μ).comp ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h1.comp continuous_snd
  have cz : ContinuousOn (fun x : ℝ × Plane => φ x.2 3) (univ ×ˢ D) :=
    ((continuous_apply 3).comp_continuousOn hφ.continuousOn).comp continuousOn_snd fun x hx => hx.2
  have cζ : Continuous (fun x : ℝ × Plane => ψ x.2 3) :=
    ((continuous_apply 3).comp hψ.continuous).comp continuous_snd
  have cm : ∀ i j, ContinuousOn (fun x : ℝ × Plane => mE (p x.2) (q x.2) x.1 i j) (univ ×ˢ D) := by
    intro i j
    have a : ∀ i μ, ContinuousOn (fun x : ℝ × Plane => p x.2 i μ + x.1 * q x.2 i μ) (univ ×ˢ D) :=
      fun i μ => (cp i μ).add (continuous_fst.mul (cq i μ)).continuousOn
    simp only [mE, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((((a i 0).mul (a j 0)).neg.add ((a i 1).mul (a j 1))).add ((a i 2).mul (a j 2))).add
      ((a i 3).mul (a j 3))
  have cm' : ∀ i j, ContinuousOn (fun x : ℝ × Plane => mE' (p x.2) (q x.2) x.1 i j) (univ ×ˢ D) := by
    intro i j
    have a : ∀ i μ, ContinuousOn (fun x : ℝ × Plane => p x.2 i μ + x.1 * q x.2 i μ) (univ ×ˢ D) :=
      fun i μ => (cp i μ).add (continuous_fst.mul (cq i μ)).continuousOn
    have b : ∀ i μ, ContinuousOn (fun x : ℝ × Plane => q x.2 i μ) (univ ×ˢ D) :=
      fun i μ => (cq i μ).continuousOn
    simp only [mE', mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((((b i 0).mul (a j 0)).neg.add ((b i 1).mul (a j 1))).add ((b i 2).mul (a j 2))).add
      ((b i 3).mul (a j 3)) |>.add
      ((((a i 0).mul (b j 0)).neg.add ((a i 1).mul (b j 1))).add ((a i 2).mul (b j 2)) |>.add
      ((a i 3).mul (b j 3)))
  have cN : ContinuousOn (fun x : ℝ × Plane => dN (p x.2) (q x.2) x.1) (univ ×ˢ D) :=
    ((cm 0 0).mul (cm 1 1)).sub ((cm 0 1).pow 2)
  have cN' : ContinuousOn (fun x : ℝ × Plane => dN' (p x.2) (q x.2) x.1) (univ ×ˢ D) :=
    (((cm' 0 0).mul (cm 1 1)).add ((cm 0 0).mul (cm' 1 1))).sub
      ((continuousOn_const.mul (cm 0 1)).mul (cm' 0 1))
  have cw : ContinuousOn (fun x : ℝ × Plane => φ x.2 3 + x.1 * ψ x.2 3) (univ ×ˢ D) :=
    cz.add (continuous_fst.mul cζ).continuousOn
  -- a tube `|ε| < δ` around the support on which everything is regular
  have hUo : IsOpen ((univ ×ˢ D) ∩ (fun x : ℝ × Plane =>
      (dN (p x.2) (q x.2) x.1, φ x.2 3 + x.1 * ψ x.2 3)) ⁻¹' (Ioi 0 ×ˢ Ioi 0)) :=
    (cN.prodMk cw).isOpen_inter_preimage (isOpen_univ.prod hD) (isOpen_Ioi.prod isOpen_Ioi)
  obtain ⟨u, v, uo, -, u0, Kv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) hKc
    hUo (by
      rintro ⟨ε, s⟩ ⟨h1, h2⟩
      have h1 : ε = 0 := h1
      subst h1
      exact ⟨⟨mem_univ _, hs h2⟩, hN s (hs h2), by simpa using hz s (hs h2)⟩)
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 uo 0 (u0 rfl)
  have reg : ∀ ε ∈ Metric.closedBall (0:ℝ) (δ / 2), ∀ s ∈ K,
      s ∈ D ∧ 0 < dN (p s) (q s) ε ∧ 0 < φ s 3 + ε * ψ s 3 := by
    intro ε hε s hsK
    have : (ε, s) ∈ u ×ˢ v :=
      ⟨hδ (Metric.closedBall_subset_ball (by linarith) hε), Kv hsK⟩
    exact ⟨hs hsK, (huv this).2.1, (huv this).2.2⟩
  set T : Set (ℝ × Plane) := Metric.closedBall (0:ℝ) (δ / 2) ×ˢ K with hT
  have Tc : IsCompact T := (isCompact_closedBall _ _).prod hKc
  have TD : T ⊆ univ ×ˢ D := fun x hx => ⟨mem_univ _, hs hx.2⟩
  have cs : ContinuousOn (fun x : ℝ × Plane => √(dN (p x.2) (q x.2) x.1)) T :=
    (cN.mono TD).sqrt
  have cA' : ContinuousOn (fun x : ℝ × Plane =>
      dA' (p x.2) (q x.2) (φ x.2 3) (ψ x.2 3) x.1) T := by
    unfold dA'
    refine ((cN'.mono TD).div (continuousOn_const.mul cs) ?_).div ((cw.mono TD).pow 2) ?_ |>.sub
      (((continuousOn_const.mul cζ.continuousOn).mul cs).div ((cw.mono TD).pow 3) ?_)
    · intro x hx
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (reg x.1 hx.1 x.2 hx.2).2.1).ne'
    · intro x hx; exact pow_ne_zero 2 (reg x.1 hx.1 x.2 hx.2).2.2.ne'
    · intro x hx; exact pow_ne_zero 3 (reg x.1 hx.1 x.2 hx.2).2.2.ne'
  obtain ⟨C, hC⟩ := Tc.exists_bound_of_continuousOn cA'
  -- off the support nothing changes
  have offK : ∀ ε : ℝ, ∀ s ∉ K, areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s = 0 := by
    intro ε s hsK
    have he : (fun s' => φ s' + ε • ψ s') =ᶠ[𝓝 s] φ := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hsK] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [areaDensity, gram, he.fderiv_eq, he.eq_of_nhds, sub_self]
  have q0 : ∀ s ∉ K, q s = 0 := fun s hsK => by
    have he : ψ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hsK] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    funext i; simp [hq, he.fderiv_eq]
  have offK_ : ∀ ε : ℝ, ∀ s ∉ K, dA' (p s) (q s) (φ s 3) (ψ s 3) ε = 0 := by
    intro ε s hsK
    simp [dA', dN', mE', mink, q0 s hsK, image_eq_zero_of_notMem_tsupport hsK]
  have onK : ∀ ε ∈ Metric.closedBall (0:ℝ) (δ / 2), ∀ s ∈ K,
      areaDensity (fun s' => φ s' + ε • ψ s') s
        = √(dN (p s) (q s) ε) / (φ s 3 + ε * ψ s 3) ^ 2 := fun ε hε s hsK =>
    areaDensity_add_smul (dφ s (hs hsK)) (dψ s) ε (reg ε hε s hsK).2.2
  have h0mem : (0:ℝ) ∈ Metric.closedBall (0:ℝ) (δ / 2) :=
    Metric.mem_closedBall_self (by linarith)
  have hnhds : Metric.ball (0:ℝ) (δ / 2) ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ (by linarith)
  have meas : ∀ ε ∈ Metric.closedBall (0:ℝ) (δ / 2), AEStronglyMeasurable
      (fun s => areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s) volume := by
    intro ε hε
    have sl : ∀ ε ∈ Metric.closedBall (0:ℝ) (δ / 2), ContinuousOn
        (fun s => √(dN (p s) (q s) ε) / (φ s 3 + ε * ψ s 3) ^ 2) K := by
      intro ε hε
      have : ContinuousOn (fun x : ℝ × Plane =>
          √(dN (p x.2) (q x.2) x.1) / (φ x.2 3 + x.1 * ψ x.2 3) ^ 2) T :=
        cs.div ((cw.mono TD).pow 2) fun x hx => pow_ne_zero 2 (reg x.1 hx.1 x.2 hx.2).2.2.ne'
      exact this.comp (f := fun s => (ε, s)) (by fun_prop) fun s hs => ⟨hε, hs⟩
    have e : (fun s => areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s)
        = K.indicator (fun s => √(dN (p s) (q s) ε) / (φ s 3 + ε * ψ s 3) ^ 2
          - √(dN (p s) (q s) 0) / (φ s 3 + 0 * ψ s 3) ^ 2) := by
      funext s
      by_cases hsK : s ∈ K
      · rw [indicator_of_mem hsK, ← onK ε hε s hsK, ← onK 0 h0mem s hsK]; simp
      · rw [indicator_of_notMem hsK, offK ε s hsK]
    rw [e]
    exact (aestronglyMeasurable_indicator_iff hKc.measurableSet).2
      (((sl ε hε).sub (sl 0 h0mem)).aestronglyMeasurable hKc.measurableSet)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ε s => areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s)
    (F' := fun ε s => dA' (p s) (q s) (φ s 3) (ψ s 3) ε)
    (bound := K.indicator fun _ => C) hnhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hnhds] with ε hε using meas ε (Metric.ball_subset_closedBall hε)
  · simp
  · have e : (fun s => dA' (p s) (q s) (φ s 3) (ψ s 3) 0)
        = K.indicator (fun s => dA' (p s) (q s) (φ s 3) (ψ s 3) 0) := by
      funext s
      by_cases hsK : s ∈ K
      · rw [indicator_of_mem hsK]
      · rw [indicator_of_notMem hsK, offK_ 0 s hsK]
    rw [e]
    have : ContinuousOn (fun s => dA' (p s) (q s) (φ s 3) (ψ s 3) 0) K :=
      cA'.comp (f := fun s => ((0:ℝ), s)) (by fun_prop) fun s hs => ⟨h0mem, hs⟩
    exact (aestronglyMeasurable_indicator_iff hKc.measurableSet).2
      (this.aestronglyMeasurable hKc.measurableSet)
  · refine .of_forall fun s ε hε => ?_
    by_cases hsK : s ∈ K
    · rw [indicator_of_mem hsK]
      exact hC (ε, s) ⟨Metric.ball_subset_closedBall hε, hsK⟩
    · rw [indicator_of_notMem hsK, offK_ ε s hsK]; simp
  · exact (integrable_indicator_iff hKc.measurableSet).2
      (integrableOn_const hKc.measure_lt_top.ne)
  · refine .of_forall fun s ε hε => ?_
    by_cases hsK : s ∈ K
    · obtain ⟨-, r1, r2⟩ := reg ε (Metric.ball_subset_closedBall hε) s hsK
      have h1 := (dA_hasDerivAt (p s) (q s) (φ s 3) (ψ s 3) ε r1 r2).sub_const (areaDensity φ s)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hε] with e he
      rw [onK e (Metric.ball_subset_closedBall he) s hsK]
    · rw [offK_ ε s hsK]
      exact (hasDerivAt_const ε (0:ℝ)).congr_of_eventuallyEq (.of_forall fun e => offK e s hsK)

/-- The integral of a derivative of a compactly supported `C¹` function is zero. -/
lemma integral_fderiv_zero {A : Plane → ℝ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A)
    (w : Plane) : ∫ s, fderiv ℝ A s w = 0 := by
  have h1 : Integrable A := hA.continuous.integrable_of_hasCompactSupport hc
  have h2 : Integrable fun s => fderiv ℝ A s w :=
    ((hA.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) w)
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Plane => (1:ℝ)) (f' := fun _ => 0) (g := A) (g' := fun s => fderiv ℝ A s w)
    (v := w) (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using h2) (by simpa using h1)
    (fun x _ => by simpa using (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).hasLineDerivAt w)
    (fun x _ => ((hA.differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt w)
  simpa using this

set_option maxHeartbeats 1600000 in
/-- **Eq. (3), extremality**: a `C²` graph `u = f, v = 0` with zero expansion is extremal. -/
theorem isExtremal_null {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f upper)
    (h4 : ∀ s ∈ upper, (shear f s).trace = 0) :
    IsExtremal (graphSurface fun s => (f s, 0)) := by
  intro n ψ hψ hc hs
  by_cases hn : n = 0
  swap
  · have : tsupport ψ = ∅ := by simpa [graphSurface, hn] using hs
    have : ψ = 0 := by
      funext s; exact image_eq_zero_of_notMem_tsupport (by simp [this])
    simp [this, hasDerivAt_const]
  have hs : tsupport ψ ⊆ upper := by simpa [graphSurface, hn] using hs
  set φ : Plane → Bulk := fun s => ofUV (f s) 0 s.1 s.2 with hφ
  show HasDerivAt (fun ε : ℝ => ∫ s, (areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s)) 0 0
  have hfd : ∀ s ∈ upper, ContDiffAt ℝ 2 f s := fun s hs => hf.contDiffAt (isOpen_upper.mem_nhds hs)
  have dφ : ∀ s ∈ upper, ∀ w : Plane, fderiv ℝ φ s w = ofUV (fderiv ℝ f s w) 0 w.1 w.2 := by
    intro s hs w
    have := ofUV_hasFDerivAt4 (u := f) (v := fun _ => 0) (y := fun s => s.1) (z := fun s => s.2)
      ((hfd s hs).differentiableAt (by norm_num)) (differentiableAt_const _) differentiableAt_fst
      differentiableAt_snd w
    rw [hφ, this]
    simp [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
  have cφ : ContDiffOn ℝ 2 φ upper := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · simpa [hφ, ofUV] using hf.div_const 2
    · simpa [hφ, ofUV] using (hf.neg).div_const 2
    · simpa [hφ, ofUV] using contDiff_fst.contDiffOn
    · simpa [hφ, ofUV] using contDiff_snd.contDiffOn
  have key := hasDerivAt_area (φ := φ) (ψ := ψ) isOpen_upper cφ (fun s hs => by have h : 0 < s.2 := hs; simpa [hφ, ofUV] using h)
    (fun s hs => by simp [dN, mE, dφ s hs, mink_ofUV, pbasis]) hψ hc hs
  refine key.congr_deriv ?_
  -- the derivative is a divergence
  let W : Plane → ℝ := fun s => ψ s 0 + ψ s 1
  let A : Plane → ℝ := fun s => (ψ s 2 - pd 0 f s * W s / 2) * (s.2 ^ 2)⁻¹
  let B : Plane → ℝ := fun s => (ψ s 3 - pd 1 f s * W s / 2) * (s.2 ^ 2)⁻¹
  have cψ : ∀ μ, ContDiff ℝ ∞ fun s => ψ s μ := fun μ => (contDiff_pi.1 hψ) μ
  have zero_off : ∀ s ∉ tsupport ψ, ψ =ᶠ[𝓝 s] fun _ => 0 := fun s hsK => by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hsK] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have reg : ∀ (i : Fin 2) (μ : Fin 4),
      ContDiff ℝ 1 fun s : Plane => (ψ s μ - pd i f s * W s / 2) * (s.2 ^ 2)⁻¹ := by
    intro i μ
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hsK : s ∈ tsupport ψ
    · have hsu := hs hsK
      have hz : s.2 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsu)
      have p1 : ContDiffAt ℝ 1 (pd i f) s :=
        ((hfd s hsu).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have w1 : ContDiffAt ℝ 1 W s := (((cψ 0).add (cψ 1)).of_le (by simp)).contDiffAt
      exact ((((cψ μ).of_le (by simp)).contDiffAt).sub ((p1.mul w1).div_const 2)).mul
        ((contDiffAt_snd.pow 2).inv hz)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [zero_off s hsK] with x hx
      simp [W, hx]
  have comp : ∀ (i : Fin 2) (μ : Fin 4),
      HasCompactSupport fun s : Plane => (ψ s μ - pd i f s * W s / 2) * (s.2 ^ 2)⁻¹ := by
    intro i μ
    refine hc.mono' fun s hs => ?_
    by_contra h
    have h : ψ s = 0 := image_eq_zero_of_notMem_tsupport h
    exact hs (by simp [W, h])
  have iA := integral_fderiv_zero (reg 0 2) (comp 0 2) (pbasis 0)
  have iB := integral_fderiv_zero (reg 1 3) (comp 1 3) (pbasis 1)
  have jA : Integrable fun s => fderiv ℝ A s (pbasis 0) :=
    (((reg 0 2).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((comp 0 2).fderiv_apply (𝕜 := ℝ) _)
  have jB : Integrable fun s => fderiv ℝ B s (pbasis 1) :=
    (((reg 1 3).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((comp 1 3).fderiv_apply (𝕜 := ℝ) _)
  have tot : ∫ s, (fderiv ℝ A s (pbasis 0) + fderiv ℝ B s (pbasis 1)) = 0 := by
    rw [integral_add jA jB]; exact (congrArg₂ (· + ·) iA iB).trans (add_zero 0)
  refine Eq.trans ?_ tot
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hsK : s ∈ tsupport ψ
  · have hsu := hs hsK
    have hz : (0:ℝ) < s.2 := hsu
    have dψ : ∀ μ, HasFDerivAt (fun s => ψ s μ)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).comp (fderiv ℝ ψ s)) s :=
      fun μ => (hasFDerivAt_pi'.1 (hψ.differentiable (by simp) s).hasFDerivAt) μ
    have dW := (dψ 0).add (dψ 1)
    have dinv : HasFDerivAt (fun s : Plane => (s.2 ^ 2)⁻¹)
        ((-(2 * s.2) / (s.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) s := by
      have h1 : HasDerivAt (fun z : ℝ => (z ^ 2)⁻¹) (-(2 * s.2) / (s.2 ^ 2) ^ 2) s.2 := by
        simpa using (hasDerivAt_pow 2 s.2).fun_inv (pow_ne_zero 2 hz.ne')
      exact h1.comp_hasFDerivAt s hasFDerivAt_snd
    have dpd := fun i => (pd_differentiable (hfd s hsu) i).hasFDerivAt
    have fA : fderiv ℝ A s (pbasis 0) = (fderiv ℝ ψ s (pbasis 0) 2
        - (pd 0 (pd 0 f) s * W s + pd 0 f s * (fderiv ℝ ψ s (pbasis 0) 0 + fderiv ℝ ψ s (pbasis 0) 1)) / 2)
          / s.2 ^ 2 := by
      have h := (((dψ 2).sub (((dpd 0).mul dW).mul_const (2⁻¹:ℝ))).mul dinv).fderiv
      have e : A = fun s => (ψ s 2 - pd 0 f s * (ψ s 0 + ψ s 1) * 2⁻¹) * (s.2 ^ 2)⁻¹ := by
        funext s; simp only [A, W, div_eq_mul_inv]
      rw [e]
      erw [h]
      simp [pbasis, pd, W]
      ring
    have fB : fderiv ℝ B s (pbasis 1) = (fderiv ℝ ψ s (pbasis 1) 3
        - (pd 1 (pd 1 f) s * W s + pd 1 f s * (fderiv ℝ ψ s (pbasis 1) 0 + fderiv ℝ ψ s (pbasis 1) 1)) / 2)
          / s.2 ^ 2 - 2 * (ψ s 3 - pd 1 f s * W s / 2) / s.2 ^ 3 := by
      have h := (((dψ 3).sub (((dpd 1).mul dW).mul_const (2⁻¹:ℝ))).mul dinv).fderiv
      have e : B = fun s => (ψ s 3 - pd 1 f s * (ψ s 0 + ψ s 1) * 2⁻¹) * (s.2 ^ 2)⁻¹ := by
        funext s; simp only [B, W, div_eq_mul_inv]
      rw [e]
      erw [h]
      simp [pbasis, pd, W]
      field_simp
      ring
    have h4' := h4 s hsu
    rw [shear_trace] at h4'
    have e0 : φ s 3 = s.2 := by simp [hφ, ofUV]
    have eN : dN (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i)) 0 = 1 := by
      simp [dN, mE, dφ s hsu, mink_ofUV, pbasis]
    have eN' : dN' (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i)) 0
        = 2 * (fderiv ℝ ψ s (pbasis 0) 2 - pd 0 f s * (fderiv ℝ ψ s (pbasis 0) 0
            + fderiv ℝ ψ s (pbasis 0) 1) / 2)
          + 2 * (fderiv ℝ ψ s (pbasis 1) 3 - pd 1 f s * (fderiv ℝ ψ s (pbasis 1) 0
            + fderiv ℝ ψ s (pbasis 1) 1) / 2) := by
      have b0 : (pbasis 0).1 = 1 := rfl
      have b0' : (pbasis 0).2 = 0 := rfl
      have b1 : (pbasis 1).1 = 0 := rfl
      have b1' : (pbasis 1).2 = 1 := rfl
      have g0 : fderiv ℝ f s (pbasis 0) = pd 0 f s := rfl
      have g1 : fderiv ℝ f s (pbasis 1) = pd 1 f s := rfl
      simp only [dN', mE, mE', zero_smul, add_zero, dφ s hsu, mink_ofUV, b0, b0', b1, b1', g0, g1]
      simp [mink, ofUV]
      ring
    have lap : pd 0 (pd 0 f) s = 2 * pd 1 f s / s.2 - pd 1 (pd 1 f) s := by linarith
    have goal : ∀ N N' a b : ℝ, N = 1 → a = (fderiv ℝ ψ s (pbasis 0) 2
        - (pd 0 (pd 0 f) s * W s + pd 0 f s * (fderiv ℝ ψ s (pbasis 0) 0
          + fderiv ℝ ψ s (pbasis 0) 1)) / 2) / s.2 ^ 2 →
        b = (fderiv ℝ ψ s (pbasis 1) 3
        - (pd 1 (pd 1 f) s * W s + pd 1 f s * (fderiv ℝ ψ s (pbasis 1) 0
          + fderiv ℝ ψ s (pbasis 1) 1)) / 2) / s.2 ^ 2
          - 2 * (ψ s 3 - pd 1 f s * W s / 2) / s.2 ^ 3 →
        N' = 2 * (fderiv ℝ ψ s (pbasis 0) 2 - pd 0 f s * (fderiv ℝ ψ s (pbasis 0) 0
            + fderiv ℝ ψ s (pbasis 0) 1) / 2)
          + 2 * (fderiv ℝ ψ s (pbasis 1) 3 - pd 1 f s * (fderiv ℝ ψ s (pbasis 1) 0
            + fderiv ℝ ψ s (pbasis 1) 1) / 2) →
        N' / (2 * √N) / (s.2 + 0 * ψ s 3) ^ 2 - 2 * ψ s 3 * √N / (s.2 + 0 * ψ s 3) ^ 3 = a + b := by
      intro N N' a b h1 h2 h3 h5
      rw [h1, h2, h3, h5, lap, Real.sqrt_one, zero_mul, add_zero]
      field_simp
      ring
    have := goal _ _ _ _ eN fA fB eN'
    simp only [dA', e0]
    exact this
  · have h0 := zero_off s hsK
    have q0 : fderiv ℝ ψ s = 0 := by rw [h0.fderiv_eq]; simp
    have a0 : A =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [h0] with x hx; simp [A, W, hx]
    have b0 : B =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [h0] with x hx; simp [B, W, hx]
    simp [dA', dN', mE', mink, q0, h0.eq_of_nhds, a0.fderiv_eq, b0.fderiv_eq]

end CleanHRT
