import CleanSecond.Iface

/-! Piece B2: a divergence-free flux through the growing box. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace FluxAux

lemma box_eq (ε : ℝ) : generatorBox ε = Icc ((-(1/ε), ε) : Plane) (1/ε, 1/ε) := by
  ext s
  simp only [generatorBox, mem_ofPred_eq, mem_Icc, Prod.le_def, abs_le]
  tauto

lemma box_upper {ε : ℝ} (h : 0 < ε) : generatorBox ε ⊆ upper := fun _ hs => h.trans_le hs.1

lemma box_compact (ε : ℝ) : IsCompact (generatorBox ε) := by
  rw [box_eq]; exact isCompact_Icc

/-- A function continuous on the half-plane is integrable on the box. -/
lemma box_integrable {F : Plane → ℝ} {ε : ℝ} (h : 0 < ε) (hF : ContinuousOn F upper) :
    IntegrableOn F (generatorBox ε) :=
  (hF.mono (box_upper h)).integrableOn_compact (box_compact ε)

lemma pd_cont {F : Plane → ℝ} (hF : ∀ s ∈ upper, ContDiffAt ℝ 1 F s) (i) :
    ContinuousOn (pd i F) upper := fun s hs =>
  (((hF s hs).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt

lemma cont {F : Plane → ℝ} (hF : ∀ s ∈ upper, ContDiffAt ℝ 1 F s) : ContinuousOn F upper :=
  fun s hs => (hF s hs).continuousAt.continuousWithinAt

lemma test_div {φ Y Z : Plane → ℝ} (hφ : ∀ s ∈ upper, ContDiffAt ℝ 1 φ s)
    (hY : ∀ s ∈ upper, ContDiffAt ℝ 1 Y s) (hZ : ∀ s ∈ upper, ContDiffAt ℝ 1 Z s)
    (hd : ∀ s ∈ upper, fluxDiv Y Z s = 0) (s) (hs : s ∈ upper) :
    fluxTest Y Z φ s = pd 0 (fun s => φ s * Y s) s + pd 1 (fun s => φ s * Z s) s := by
  have a := (hφ s hs).differentiableAt (by norm_num)
  have b := (hY s hs).differentiableAt (by norm_num)
  have c := (hZ s hs).differentiableAt (by norm_num)
  have H := hd s hs
  unfold fluxDiv at H
  unfold fluxTest
  have e0 : pd 0 (fun s => φ s * Y s) s = φ s * pd 0 Y s + Y s * pd 0 φ s := by
    unfold pd; rw [fderiv_fun_mul a b]; rfl
  have e1 : pd 1 (fun s => φ s * Z s) s = φ s * pd 1 Z s + Z s * pd 1 φ s := by
    unfold pd; rw [fderiv_fun_mul a c]; rfl
  rw [e0, e1]
  linear_combination -φ s * H

theorem box_flux {φ Y Z : Plane → ℝ} (hφ : ∀ s ∈ upper, ContDiffAt ℝ 1 φ s)
    (hY : ∀ s ∈ upper, ContDiffAt ℝ 1 Y s) (hZ : ∀ s ∈ upper, ContDiffAt ℝ 1 Z s)
    (hd : ∀ s ∈ upper, fluxDiv Y Z s = 0) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∫ s in generatorBox ε, fluxTest Y Z φ s =
      (((∫ y in (-(1/ε))..(1/ε), φ (y,1/ε) * Z (y,1/ε)) - ∫ y in (-(1/ε))..(1/ε), φ (y,ε) * Z (y,ε)) +
        ∫ z in ε..(1/ε), φ (1/ε,z) * Y (1/ε,z)) - ∫ z in ε..(1/ε), φ (-(1/ε),z) * Y (-(1/ε),z) := by
  have R1 : 1 < 1/ε := by rw [lt_div_iff₀ h0]; linarith
  have cY : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => φ s * Y s) s := fun s hs => (hφ s hs).mul (hY s hs)
  have cZ : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => φ s * Z s) s := fun s hs => (hφ s hs).mul (hZ s hs)
  have sub := box_upper h0
  have m : MeasurableSet (generatorBox ε) := (box_compact ε).measurableSet
  rw [setIntegral_congr_fun m fun s hs => test_div hφ hY hZ hd s (sub hs)]
  have I := box_integrable h0 ((pd_cont cY 0).add (pd_cont cZ 1))
  have K := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun s => φ s * Y s) (fun s => φ s * Z s)
    (fderiv ℝ fun s => φ s * Y s) (fderiv ℝ fun s => φ s * Z s) (-(1/ε), ε) (1/ε, 1/ε)
    ⟨by show -(1/ε) ≤ 1/ε; linarith, by show ε ≤ 1/ε; linarith⟩
    (by rw [← box_eq]; exact (cont cY).mono sub) (by rw [← box_eq]; exact (cont cZ).mono sub)
    (fun x hx => ((cY x (h0.trans hx.2.1)).differentiableAt (by norm_num)).hasFDerivAt)
    (fun x hx => ((cZ x (h0.trans hx.2.1)).differentiableAt (by norm_num)).hasFDerivAt)
    (by rw [← box_eq]; exact I)
  rw [← box_eq] at K
  exact K

lemma arctan_bound (R : ℝ) : ∫ y in (-R)..R, (1 + y^2)⁻¹ ≤ 4 := by
  rw [integral_inv_one_add_sq]
  have := Real.arctan_lt_pi_div_two R
  have := Real.neg_pi_div_two_lt_arctan (-R)
  linarith [Real.pi_lt_four]

lemma rho_ge (y z : ℝ) (hR : 0 ≤ R) (h : R ≤ |y| ∨ R ≤ |z|) : R^3*R ≤ rho (y,z)^4 := by
  have : R ≤ rho (y,z) := by
    rcases h with h | h
    · exact h.trans (fst_le_rho (y,z))
    · refine h.trans ?_
      have := norm_snd_le ((y,z) : Plane)
      rw [Real.norm_eq_abs] at this
      unfold rho; linarith
  calc R^3*R = R^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ hR this 4

end FluxAux
open FluxAux

theorem boxFlux : BoxFlux := by
  intro φ Y Z M R₀ hφ hY hZ hd bZ bY
  have M0 : 0 ≤ M := by
    have h := (abs_nonneg _).trans (bZ (0,1) (by show (0:ℝ) < 1; norm_num))
    have r := pow_pos (rhoS_pos (0,1)) 4
    rw [le_div_iff₀ r] at h
    simpa using h
  -- the bound for each small ε
  have key : ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖∫ s in generatorBox ε, fluxTest Y Z φ s‖ ≤ 4*M*ε + 4*M*ε^2 := by
    have T : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin, T.eventually (eventually_ge_atTop R₀),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with ε h0 hR h1
    have h0 : 0 < ε := h0
    rw [box_flux hφ hY hZ hd h0 h1]
    set R := 1/ε with hRd
    have R1 : 1 < R := by rw [hRd, lt_div_iff₀ h0]; linarith
    have R0 : 0 < R := by linarith
    have eR : ε = 1/R := by rw [hRd, one_div_one_div]
    -- far edges
    have far : ∀ y z : ℝ, 0 < z → z ≤ R → (R ≤ |y| ∨ R ≤ |z|) → M*z/rho (y,z)^4 ≤ M*ε^3 := by
      intro y z hz hzR h
      have hr := rho_ge y z R0.le h
      calc M*z/rho (y,z)^4 ≤ M*R/(R^3*R) := by gcongr
        _ = M*ε^3 := by rw [eR]; field_simp
    have top : ‖∫ y in (-R)..R, φ (y,R) * Z (y,R)‖ ≤ 2*M*ε^2 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*ε^3) fun y _ => ?_).trans_eq ?_
      · exact (bZ (y,R) R0).trans (far y R R0 le_rfl (.inr (le_abs_self _)))
      · rw [sub_neg_eq_add, abs_of_pos (by linarith), eR]; field_simp; ring
    have side : ∀ y, |y| = R → ‖∫ z in ε..R, φ (y,z) * Y (y,z)‖ ≤ M*ε^2 := by
      intro y hy
      have hεR : ε ≤ R := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*ε^3) fun z hz => ?_).trans ?_
      · rw [uIoc_of_le hεR] at hz
        have z0 : 0 < z := h0.trans hz.1
        exact (bY (y,z) z0 (by show R₀ ≤ |y|; rw [hy]; exact hR)).trans (far y z z0 hz.2 (.inl hy.ge))
      · rw [abs_of_nonneg (by linarith)]
        calc M*ε^3*(R-ε) ≤ M*ε^3*R := by gcongr; linarith
          _ = M*ε^2 := by rw [eR]; field_simp
    have bot : ‖∫ y in (-R)..R, φ (y,ε) * Z (y,ε)‖ ≤ 4*M*ε := by
      have hle : -R ≤ R := by linarith
      have ci : IntervalIntegrable (fun y : ℝ => M*ε*(1+y^2)⁻¹) volume (-R) R :=
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
          fun y => by show (1:ℝ)+y^2 ≠ 0; positivity)).intervalIntegrable _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le hle (.of_forall fun y _ => ?_) ci).trans ?_
      · refine (bZ (y,ε) h0).trans ?_
        have h := fst_le_rho (y,ε)
        have r1 := one_le_rho (y,ε)
        have : 1+y^2 ≤ rho (y,ε)^4 := by
          have r2 : 1 + |y| ≤ rho (y,ε) := by
            have := norm_fst_le ((y,ε) : Plane)
            rw [Real.norm_eq_abs] at this
            unfold rho; linarith
          calc 1+y^2 ≤ (1+|y|)^2 := by nlinarith [sq_abs y, abs_nonneg y]
            _ ≤ rho (y,ε)^2 := by gcongr
            _ ≤ rho (y,ε)^4 := pow_le_pow_right₀ r1 (by norm_num)
        rw [div_eq_mul_inv]
        show M*ε*(rho (y,ε)^4)⁻¹ ≤ _
        gcongr
      · rw [intervalIntegral.integral_const_mul]
        calc M*ε*(∫ y in (-R)..R, (1+y^2)⁻¹) ≤ M*ε*4 := by gcongr; exact arctan_bound R
          _ = _ := by ring
    have s1 := side R (abs_of_pos R0)
    have s2 := side (-R) (by rw [abs_neg, abs_of_pos R0])
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_
    linarith
  refine squeeze_zero_norm' key ?_
  have : Continuous fun ε : ℝ => 4*M*ε + 4*M*ε^2 := by fun_prop
  simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

end CleanHRT
#print axioms CleanHRT.boxFlux
