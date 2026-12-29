import CleanExist.Interface2
import CleanHRT.Variation

/-!
# The first variation in divergence form

`hasDerivAt_area_brk`: the first variation of the area of a `C²` spacelike patch is minus the integral
of the divergence-form bracket `brk φ μ` against the deformation. `brk_eq_zero`: if it vanishes for all
smooth deformations with compact support in the patch, so does the bracket.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.Extremal

/-- Signs of the flat metric. -/
def sg (μ : Fin 4) : ℝ := if μ = 0 then -1 else 1

/-- Adjugate of the flat Gram matrix. -/
def adjG (φ : Plane → Bulk) (i j : Fin 2) (s : Plane) : ℝ :=
  if i = j then fgram φ s (1 - i) (1 - i) else -fgram φ s 0 1

/-- The coefficient `z⁻² w γ^{ij}`, `w = √det γ`. -/
def cf (φ : Plane → Bulk) (i j : Fin 2) (s : Plane) : ℝ :=
  adjG φ i j s / (√(fdet φ s) * φ s 3 ^ 2)

/-- Component `μ`, direction `j`, of the momentum `z⁻² w γ^{ij} ∂_i φ`. -/
def mom (φ : Plane → Bulk) (μ : Fin 4) (j : Fin 2) (s : Plane) : ℝ :=
  cf φ 0 j s * pd 0 (fun s' => φ s' μ) s + cf φ 1 j s * pd 1 (fun s' => φ s' μ) s

/-- The Euler-Lagrange bracket. -/
def brk (φ : Plane → Bulk) (μ : Fin 4) (s : Plane) : ℝ :=
  pd 0 (mom φ μ 0) s + pd 1 (mom φ μ 1) s
    + if μ = 3 then 2 * √(fdet φ s) / φ s 3 ^ 3 else 0

lemma pd_comp {φ : Plane → Bulk} {s : Plane} (h : DifferentiableAt ℝ φ s) (i : Fin 2) (μ : Fin 4) :
    pd i (fun s' => φ s' μ) s = fderiv ℝ φ s (pbasis i) μ := by
  have := ((hasFDerivAt_pi'.1 h.hasFDerivAt) μ).fderiv
  unfold pd
  erw [this]
  rfl

lemma fgram_eq {φ : Plane → Bulk} {s : Plane} (h : DifferentiableAt ℝ φ s) (i j : Fin 2) :
    fgram φ s i j = -(pd i (fun s' => φ s' 0) s * pd j (fun s' => φ s' 0) s)
      + pd i (fun s' => φ s' 1) s * pd j (fun s' => φ s' 1) s
      + pd i (fun s' => φ s' 2) s * pd j (fun s' => φ s' 2) s
      + pd i (fun s' => φ s' 3) s * pd j (fun s' => φ s' 3) s := by
  simp only [pd_comp h, fgram, mink]

lemma dN_zero (φ ψ : Plane → Bulk) (s : Plane) :
    dN (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i)) 0 = fdet φ s := by
  simp [dN, mE, fdet, fgram]

/-- Pointwise first variation in terms of the momentum. -/
lemma dA'_eq {φ ψ : Plane → Bulk} {s : Plane} (h : DifferentiableAt ℝ φ s)
    (h' : DifferentiableAt ℝ ψ s) (hd : 0 < fdet φ s) (hz : 0 < φ s 3) :
    dA' (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i)) (φ s 3) (ψ s 3) 0
      = ∑ μ, sg μ * (mom φ μ 0 s * pd 0 (fun s' => ψ s' μ) s
          + mom φ μ 1 s * pd 1 (fun s' => ψ s' μ) s)
        - 2 * √(fdet φ s) / φ s 3 ^ 3 * ψ s 3 := by
  have hw := (Real.sqrt_pos.2 hd).ne'
  have hz' := hz.ne'
  unfold dA'
  rw [dN_zero]
  simp only [dN', mE, mE', zero_smul, add_zero, zero_mul, mom, cf, adjG, fgram, pd_comp h,
    pd_comp h', Fin.sum_univ_four, sg]
  generalize √(fdet φ s) = w at *
  simp [mink]
  field_simp
  ring

section Regularity
variable {φ : Plane → Bulk} {D : Set Plane} {s : Plane}

lemma comp_contDiffAt (h : ContDiffAt ℝ 2 φ s) (μ : Fin 4) :
    ContDiffAt ℝ 2 (fun s' => φ s' μ) s := (contDiffAt_pi.1 h) μ

lemma pd_contDiffAt {f : Plane → ℝ} (h : ContDiffAt ℝ 2 f s) (i : Fin 2) :
    ContDiffAt ℝ 1 (pd i f) s :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma ev_diff (h : ContDiffAt ℝ 2 φ s) : ∀ᶠ x in 𝓝 s, DifferentiableAt ℝ φ x := by
  filter_upwards [h.eventually (by simp)] with x hx
  exact hx.differentiableAt (by norm_num)

lemma fgram_contDiffAt (h : ContDiffAt ℝ 2 φ s) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun x => fgram φ x i j) s := by
  have p : ∀ i μ, ContDiffAt ℝ 1 (pd i fun s' => φ s' μ) s := fun i μ =>
    pd_contDiffAt (comp_contDiffAt h μ) i
  refine ContDiffAt.congr_of_eventuallyEq (((((p i 0).mul (p j 0)).neg.add
    ((p i 1).mul (p j 1))).add ((p i 2).mul (p j 2))).add ((p i 3).mul (p j 3))) ?_
  filter_upwards [ev_diff h] with x hx using fgram_eq hx i j

lemma fdet_contDiffAt (h : ContDiffAt ℝ 2 φ s) : ContDiffAt ℝ 1 (fdet φ) s :=
  ((fgram_contDiffAt h 0 0).mul (fgram_contDiffAt h 1 1)).sub ((fgram_contDiffAt h 0 1).pow 2)

lemma adjG_contDiffAt (h : ContDiffAt ℝ 2 φ s) (i j : Fin 2) : ContDiffAt ℝ 1 (adjG φ i j) s := by
  unfold adjG
  split_ifs
  · exact fgram_contDiffAt h _ _
  · exact (fgram_contDiffAt h _ _).neg

lemma cf_contDiffAt (h : ContDiffAt ℝ 2 φ s) (hd : 0 < fdet φ s) (hz : 0 < φ s 3) (i j : Fin 2) :
    ContDiffAt ℝ 1 (cf φ i j) s :=
  (adjG_contDiffAt h i j).div (((fdet_contDiffAt h).sqrt hd.ne').mul
    (((comp_contDiffAt h 3).of_le (by norm_num)).pow 2))
    (mul_ne_zero (Real.sqrt_pos.2 hd).ne' (pow_ne_zero 2 hz.ne'))

lemma mom_contDiffAt (h : ContDiffAt ℝ 2 φ s) (hd : 0 < fdet φ s) (hz : 0 < φ s 3) (μ : Fin 4)
    (j : Fin 2) : ContDiffAt ℝ 1 (mom φ μ j) s :=
  ((cf_contDiffAt h hd hz 0 j).mul (pd_contDiffAt (comp_contDiffAt h μ) 0)).add
    ((cf_contDiffAt h hd hz 1 j).mul (pd_contDiffAt (comp_contDiffAt h μ) 1))

lemma pd_continuousAt {f : Plane → ℝ} (h : ContDiffAt ℝ 1 f s) (i : Fin 2) :
    ContinuousAt (pd i f) s :=
  ((h.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const

lemma brk_continuousAt (h : ContDiffAt ℝ 2 φ s) (hd : 0 < fdet φ s) (hz : 0 < φ s 3) (μ : Fin 4) :
    ContinuousAt (brk φ μ) s := by
  refine ((pd_continuousAt (mom_contDiffAt h hd hz μ 0) 0).add
    (pd_continuousAt (mom_contDiffAt h hd hz μ 1) 1)).add ?_
  split_ifs
  · exact ((((fdet_contDiffAt h).continuousAt).sqrt).const_mul 2).div
      ((comp_contDiffAt h 3).continuousAt.pow 3) (pow_ne_zero 3 hz.ne')
  · exact continuousAt_const

end Regularity

lemma pd_mul {f g : Plane → ℝ} {s : Plane} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) (i : Fin 2) :
    pd i (fun x => f x * g x) s = pd i f s * g s + f s * pd i g s := by
  unfold pd
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp; ring

/-- Integration by parts, one component and one direction. -/
lemma ibp {D : Set Plane} {F χ : Plane → ℝ}
    (hF : ∀ s ∈ D, ContDiffAt ℝ 1 F s) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ D) (i : Fin 2) :
    Integrable (fun s => pd i F s * χ s + F s * pd i χ s) ∧
      ∫ s, (pd i F s * χ s + F s * pd i χ s) = 0 := by
  have off : ∀ s ∉ tsupport χ, χ =ᶠ[𝓝 s] fun _ => 0 := fun s hsK => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hsK] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have c1 : ContDiff ℝ 1 fun s => F s * χ s := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hsK : s ∈ tsupport χ
    · exact (hF s (hs hsK)).mul ((hχ.of_le (by simp)).contDiffAt)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [off s hsK] with x hx
      simp [hx]
  have cc : HasCompactSupport fun s => F s * χ s := hc.mul_left
  have e : (fun s => pd i F s * χ s + F s * pd i χ s)
      = fun s => fderiv ℝ (fun s => F s * χ s) s (pbasis i) := by
    funext s
    by_cases hsK : s ∈ tsupport χ
    · exact (pd_mul ((hF s (hs hsK)).differentiableAt (by norm_num))
        (hχ.differentiable (by simp) s) i).symm
    · have h0 := off s hsK
      have h1 : (fun s => F s * χ s) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [h0] with x hx; simp [hx]
      simp [pd, h1.fderiv_eq, h0.fderiv_eq, h0.eq_of_nhds]
  rw [e]
  exact ⟨((c1.continuous_fderiv (by norm_num)).clm_apply
    continuous_const).integrable_of_hasCompactSupport (cc.fderiv_apply (𝕜 := ℝ) _),
    integral_fderiv_zero c1 cc _⟩

/-- **First variation in divergence form.** -/
theorem hasDerivAt_area_brk {φ ψ : Plane → Bulk} {D : Set Plane} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) (hz : ∀ s ∈ D, 0 < φ s 3) (hN : ∀ s ∈ D, 0 < fdet φ s)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D) :
    HasDerivAt (fun ε : ℝ => ∫ s, (areaDensity (fun s' => φ s' + ε • ψ s') s - areaDensity φ s))
      (-∫ s, ∑ μ, sg μ * (brk φ μ s * ψ s μ)) 0 := by
  have hA : ∀ s ∈ D, ContDiffAt ℝ 2 φ s := fun s h => hφ.contDiffAt (hD.mem_nhds h)
  refine (hasDerivAt_area hD hφ hz (fun s h => by rw [dN_zero]; exact hN s h) hψ hc hs).congr_deriv ?_
  have cψ : ∀ μ, ContDiff ℝ ∞ fun s => ψ s μ := fun μ => (contDiff_pi.1 hψ) μ
  have sψ : ∀ μ, tsupport (fun s => ψ s μ) ⊆ tsupport ψ := fun μ =>
    closure_mono fun s hs h0 => hs (by simp [h0])
  have kψ : ∀ μ, HasCompactSupport fun s => ψ s μ := fun μ =>
    hc.of_isClosed_subset (isClosed_tsupport _) (sψ μ)
  have I : ∀ μ j, _ := fun μ j => ibp (F := mom φ μ j)
    (fun s h => mom_contDiffAt (hA s h) (hN s h) (hz s h) μ j) (cψ μ) (kψ μ) ((sψ μ).trans hs) j
  set J : Plane → ℝ := fun s => ∑ μ, sg μ *
    ((pd 0 (mom φ μ 0) s * ψ s μ + mom φ μ 0 s * pd 0 (fun s' => ψ s' μ) s)
      + (pd 1 (mom φ μ 1) s * ψ s μ + mom φ μ 1 s * pd 1 (fun s' => ψ s' μ) s)) with hJ
  have iJ' : ∀ μ, Integrable fun s => sg μ *
    ((pd 0 (mom φ μ 0) s * ψ s μ + mom φ μ 0 s * pd 0 (fun s' => ψ s' μ) s)
      + (pd 1 (mom φ μ 1) s * ψ s μ + mom φ μ 1 s * pd 1 (fun s' => ψ s' μ) s)) := fun μ =>
    ((I μ 0).1.add (I μ 1).1).const_mul (sg μ)
  have iJ : Integrable J := integrable_finsetSum _ fun μ _ => iJ' μ
  have zJ : ∫ s, J s = 0 := by
    rw [hJ, integral_finsetSum _ fun μ _ => iJ' μ]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [integral_const_mul, integral_add (I μ 0).1 (I μ 1).1, (I μ 0).2, (I μ 1).2]
    simp
  -- the remaining integrand is continuous with compact support
  have iB : Integrable fun s => ∑ μ, sg μ * (brk φ μ s * ψ s μ) := by
    refine integrable_finsetSum _ fun μ _ => Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ (kψ μ).mul_left
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hsK : s ∈ tsupport ψ
    · exact (brk_continuousAt (hA s (hs hsK)) (hN s (hs hsK)) (hz s (hs hsK)) μ).mul
        (cψ μ).continuous.continuousAt
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hsK] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have e : ∀ s, dA' (fun i => fderiv ℝ φ s (pbasis i)) (fun i => fderiv ℝ ψ s (pbasis i))
      (φ s 3) (ψ s 3) 0 = J s - ∑ μ, sg μ * (brk φ μ s * ψ s μ) := by
    intro s
    by_cases hsK : s ∈ tsupport ψ
    · have h := hs hsK
      rw [dA'_eq ((hA s h).differentiableAt (by norm_num)) (hψ.differentiable (by simp) s)
        (hN s h) (hz s h)]
      simp only [hJ, brk, Fin.sum_univ_four, sg]
      simp
      ring
    · have h0 : ψ =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hsK] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      have h1 : ∀ μ, (fun s => ψ s μ) =ᶠ[𝓝 s] fun _ => 0 := fun μ => by
        filter_upwards [h0] with x hx; simp [hx]
      simp [hJ, dA', dN', mE', mink, h0.fderiv_eq, h0.eq_of_nhds, pd, (h1 _).fderiv_eq]
  simp only [e]
  rw [integral_sub iJ iB, zJ, zero_sub]

/-- If the first variation vanishes for all deformations of the patch, the bracket vanishes. -/
theorem brk_eq_zero {φ : Plane → Bulk} {D : Set Plane} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) (hz : ∀ s ∈ D, 0 < φ s 3) (hN : ∀ s ∈ D, 0 < fdet φ s)
    (hE : ∀ ψ : Plane → Bulk, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      HasDerivAt (fun a : ℝ => ∫ s, (areaDensity (fun s' => φ s' + a • ψ s') s - areaDensity φ s))
        0 0) (μ : Fin 4) : ∀ s ∈ D, brk φ μ s = 0 := by
  have cB : ContinuousOn (brk φ μ) D := fun s h =>
    (brk_continuousAt (hφ.contDiffAt (hD.mem_nhds h)) (hN s h) (hz s h) μ).continuousWithinAt
  have ae : ∀ᵐ s, s ∈ D → brk φ μ s = 0 := by
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (cB.locallyIntegrableOn hD.measurableSet) fun g hg hc hs => ?_
    let ψ : Plane → Bulk := fun s => Pi.single μ (g s)
    have h1 : ContDiff ℝ ∞ ψ := by
      rw [contDiff_pi]
      intro ν
      by_cases h : ν = μ
      · subst h; simpa [ψ] using hg
      · simpa [ψ, h] using contDiff_const
    have hsub : Function.support ψ ⊆ Function.support g := fun s hs h0 => hs (by simp [ψ, h0])
    have h2 : HasCompactSupport ψ := hc.mono hsub
    have h3 : tsupport ψ ⊆ D := (closure_mono hsub).trans hs
    have h4 := (hE ψ h1 h2 h3).unique (hasDerivAt_area_brk hD hφ hz hN h1 h2 h3)
    have h5 : ∀ s, ∑ ν, sg ν * (brk φ ν s * ψ s ν) = sg μ * (g s • brk φ μ s) := fun s => by
      rw [Finset.sum_eq_single μ]
      · simp [ψ, mul_comm]
      · intro ν _ h; simp [ψ, h]
      · simp
    simp only [h5, integral_const_mul] at h4
    have h6 : sg μ ≠ 0 := by unfold sg; split_ifs <;> norm_num
    have := neg_eq_zero.1 h4.symm
    exact (mul_eq_zero.1 this).resolve_left h6
  exact (volume : Measure Plane).eqOn_open_of_ae_eq (f := brk φ μ) (g := fun _ => (0:ℝ))
    ((ae_restrict_iff' hD.measurableSet).2 ae) hD cB continuousOn_const

end CleanHRT.Extremal
