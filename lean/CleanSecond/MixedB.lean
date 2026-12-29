import CleanSecond.Iface
import CleanSecond.MixedA

/-! Planar part of the change of cutoff, for a displacement `1/Z = 1/z - m`, `Y = y + ψ` with bounds
`|m| ≤ K/ρ²`, `|ψ| ≤ K z²/ρ³`. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.Mixed

/-- The area weight. -/
def w (s : Plane) : ℝ := (s.2 ^ 2)⁻¹

lemma w_nonneg (s : Plane) : 0 ≤ w s := by unfold w; positivity
lemma w_measurable : Measurable w := (measurable_snd.pow_const 2).inv

/-- The cut on the displaced point. -/
def Ub (m ψ : Plane → ℝ) (ε : ℝ) (s : Plane) : Prop :=
  (1 / s.2 - m s ≤ 1 / ε ∧ ε ≤ 1 / s.2 - m s) ∧ |s.1 + ψ s| ≤ 1 / ε

lemma Ub_measurable {m ψ : Plane → ℝ} (hm : Measurable m) (hψ : Measurable ψ) (ε : ℝ) :
    MeasurableSet {s | Ub m ψ ε s} := by
  have a : Measurable fun s : Plane => 1 / s.2 - m s := (measurable_snd.const_div 1).sub hm
  exact ((measurableSet_le a measurable_const).inter (measurableSet_le measurable_const a)).inter
    (measurableSet_le (measurable_fst.add hψ).abs measurable_const)

structure Disp (m ψ : Plane → ℝ) (K : ℝ) : Prop where
  K0 : 0 ≤ K
  K1 : K ≤ 1/2
  mm : Measurable m
  mψ : Measurable ψ
  bm : ∀ s ∈ upper, |m s| ≤ K / rho s ^ 2
  bψ : ∀ s ∈ upper, |ψ s| ≤ K * s.2 ^ 2 / rho s ^ 3

variable {m ψ : Plane → ℝ} {K : ℝ}

lemma Disp.zero (D : Disp m ψ K) : Disp m 0 K := ⟨D.K0, D.K1, D.mm, measurable_const, D.bm, fun s hs => by
  have := D.K0; have := rhoS_pos s; simp only [Pi.zero_apply, abs_zero]; positivity⟩

lemma Disp.zero' (D : Disp m ψ K) : Disp 0 0 K := ⟨D.K0, D.K1, measurable_const, measurable_const,
  fun s hs => by have := D.K0; have := rhoS_pos s; simp only [Pi.zero_apply, abs_zero]; positivity,
  fun s hs => by have := D.K0; have := rhoS_pos s; simp only [Pi.zero_apply, abs_zero]; positivity⟩

lemma rho_sq_ge (s : Plane) : 1 + s.2 ^ 2 ≤ rho s ^ 2 ∧ 1 + s.1 ^ 2 ≤ rho s ^ 2 := by
  have h1 : |s.2| ≤ ‖s‖ := norm_snd_le s
  have h2 : |s.1| ≤ ‖s‖ := norm_fst_le s
  have a1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at a1 a2
  unfold rho
  constructor <;> nlinarith [norm_nonneg s]

lemma Disp.m_le (D : Disp m ψ K) {s : Plane} (hs : s ∈ upper) :
    |m s| ≤ K / (1 + s.1 ^ 2) ∧ |m s| ≤ K ∧ |m s| ≤ 1 / 2 * (1 / s.2) := by
  have hz : 0 < s.2 := hs
  have h := D.bm s hs
  have k := D.K0
  obtain ⟨r2, r1⟩ := rho_sq_ge s
  refine ⟨h.trans (div_le_div_of_nonneg_left k (by positivity) r1),
    h.trans (div_le_self k (one_le_pow₀ (one_le_rho s))), h.trans ?_⟩
  have : s.2 ≤ rho s ^ 2 := by nlinarith [sq_nonneg (s.2 - 1/2)]
  calc K / rho s ^ 2 ≤ K / s.2 := div_le_div_of_nonneg_left k hz this
    _ ≤ (1/2) / s.2 := div_le_div_of_nonneg_right D.K1 hz.le
    _ = _ := by ring

lemma Disp.ψ_le (D : Disp m ψ K) {s : Plane} (hs : s ∈ upper) :
    |ψ s| ≤ 1 / 2 ∧ |ψ s| ≤ K / rho s * (s.2 ^ 2 / (1 + s.2 ^ 2)) := by
  have h := D.bψ s hs
  have k := D.K0
  obtain ⟨r2, r1⟩ := rho_sq_ge s
  have rp := rhoS_pos s
  have r := one_le_rho s
  have h' : |ψ s| ≤ K / rho s * (s.2 ^ 2 / (1 + s.2 ^ 2)) := by
    refine h.trans ?_
    rw [show K * s.2 ^ 2 / rho s ^ 3 = K / rho s * (s.2 ^ 2 / rho s ^ 2) by field_simp]
    gcongr
  refine ⟨h'.trans ?_, h'⟩
  have a : K / rho s ≤ 1/2 := (div_le_self k r).trans D.K1
  have b : s.2 ^ 2 / (1 + s.2 ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc _ ≤ (1/2:ℝ) * 1 := mul_le_mul a b (by positivity) (by norm_num)
    _ = _ := by ring

lemma Ub_box (D : Disp m ψ K) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {s : Plane} (hs : s ∈ upper)
    (h : Ub m ψ ε s) : s ∈ Icc (-(2/ε)) (2/ε) ×ˢ Icc (ε/2) (2/ε) := by
  have hz : 0 < s.2 := hs
  obtain ⟨-, m1, m2⟩ := D.m_le hs
  have p := (D.ψ_le hs).1
  obtain ⟨⟨a, b⟩, c⟩ := h
  rw [abs_le] at m1 m2 p c
  have R : 1 ≤ 1/ε := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2/ε = 2 * (1/ε) := by ring
  have k := D.K1
  have z1 : 1/s.2 ≤ 2/ε := by linarith
  have z2 : ε / 2 ≤ 1/s.2 := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ hz h0] at z1; linarith
  · rw [div_le_div_iff₀ (by norm_num) hz] at z2
    rw [le_div_iff₀ h0]; linarith

lemma Ub_int (D : Disp m ψ K) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    IntegrableOn (fun s => ch (Ub m ψ ε s) * w s) upper := by
  have i : Integrable ((Icc (-(2/ε)) (2/ε) ×ˢ Icc (ε/2) (2/ε)).indicator
      fun _ : Plane => ((ε/2)^2)⁻¹) := by
    rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
    exact integrableOn_const ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  refine i.integrableOn.mono' ((ch_measurable (Ub_measurable D.mm D.mψ ε)).mul
    w_measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (ch_nonneg _) (w_nonneg s))]
  by_cases h : Ub m ψ ε s
  · have H := Ub_box D h0 h1 hs h
    rw [ch_t h, indicator_of_mem H, one_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) H.2.1 2)
  · rw [ch_f h, zero_mul]
    exact indicator_nonneg (fun _ _ => by positivity) _

/-! ### The sides -/

def qs (K ε z : ℝ) : ℝ := 2 * K * ε * (z ^ 2 / (1 + z ^ 2))

lemma side_sub (D : Disp m ψ K) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {s : Plane} (hs : s ∈ upper) :
    |ch (Ub m ψ ε s) - ch (Ub m 0 ε s)| ≤ ch (|(|s.1| - 1/ε)| ≤ qs K ε s.2) := by
  refine ch_sub_le' fun hr => ?_
  have R : 1 ≤ 1/ε := by rw [le_div_iff₀ h0]; linarith
  obtain ⟨p, p'⟩ := D.ψ_le hs
  have t1 : |s.1 + ψ s| ≤ |s.1| + |ψ s| := abs_add_le _ _
  have t2 : |s.1| ≤ |s.1 + ψ s| + |ψ s| := by
    have := abs_sub (s.1 + ψ s) (ψ s); rwa [add_sub_cancel_right] at this
  have key : |(|s.1| - 1/ε)| ≤ |ψ s| → False := fun H => hr (by
    have H1 := abs_le.1 H
    have r : 1/(2*ε) ≤ rho s := by
      have a : |s.1| ≤ ‖s‖ := norm_fst_le s
      have e : 1/(2*ε) = 1/2 * (1/ε) := by field_simp
      unfold rho; rw [e]; linarith
    refine H.trans (p'.trans ?_)
    unfold qs
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (rhoS_pos s)]
    rw [div_le_iff₀ (by positivity)] at r
    nlinarith [D.K0])
  unfold Ub
  simp only [Pi.zero_apply, add_zero]
  refine and_congr_right fun _ => ⟨fun a => ?_, fun a => ?_⟩
  · by_contra b
    exact key (by rw [abs_le]; constructor <;> linarith)
  · by_contra b
    exact key (by rw [abs_le]; constructor <;> linarith)

lemma side_line (R q c : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    ∫⁻ y : ℝ, ENNReal.ofReal (ch (|(|y| - R)| ≤ q) * c) ≤ ENNReal.ofReal (4 * q * c) := by
  let G : ℝ → ℝ := fun y => (ch (y ∈ Icc (R-q) (R+q)) + ch (y ∈ Icc (-R-q) (-R+q))) * c
  have iG : Integrable G := ((ch_Icc_int _ _).add (ch_Icc_int _ _)).mul_const c
  have e : ∫ y, G y = 4 * q * c := by
    change ∫ y, (ch (y ∈ Icc (R-q) (R+q)) + ch (y ∈ Icc (-R-q) (-R+q))) * c = _
    rw [integral_mul_const, integral_add (ch_Icc_int _ _) (ch_Icc_int _ _),
      ch_Icc_integral (by linarith), ch_Icc_integral (by linarith)]
    ring
  rw [← e, ofReal_integral_eq_lintegral_ofReal iG (.of_forall fun y =>
    mul_nonneg (add_nonneg (ch_nonneg _) (ch_nonneg _)) hc)]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hc)
  by_cases h : |(|y| - R)| ≤ q
  · rw [ch_t h]
    rw [abs_le] at h
    rcases abs_cases y with ⟨a, _⟩ | ⟨a, _⟩
    · rw [ch_t (p := y ∈ Icc (R-q) (R+q)) ⟨by linarith, by linarith⟩]
      linarith [ch_nonneg (y ∈ Icc (-R-q) (-R+q))]
    · rw [ch_t (p := y ∈ Icc (-R-q) (-R+q)) ⟨by linarith, by linarith⟩]
      linarith [ch_nonneg (y ∈ Icc (R-q) (R+q))]
  · rw [ch_f h]; exact add_nonneg (ch_nonneg _) (ch_nonneg _)

lemma upper_eq : upper = (univ : Set ℝ) ×ˢ Ioi (0:ℝ) := by ext s; simp [upper]

lemma restrict_upper : (volume : Measure Plane).restrict upper
    = (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ))) := by
  rw [upper_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

lemma side_measurable (K ε : ℝ) : Measurable fun s : Plane => ch (|(|s.1| - 1/ε)| ≤ qs K ε s.2) := by
  have a : Measurable fun s : Plane => |(|s.1| - 1/ε)| := by fun_prop
  have b : Measurable fun s : Plane => qs K ε s.2 := by unfold qs; fun_prop
  exact ch_measurable (measurableSet_le a b)

lemma side_bound (D : Disp m ψ K) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    |∫ s in upper, (ch (Ub m ψ ε s) - ch (Ub m 0 ε s)) * w s| ≤ 8 * K * Real.pi * ε := by
  have k := D.K0
  have H : ‖∫ s in upper, (ch (Ub m ψ ε s) - ch (Ub m 0 ε s)) * w s‖ₑ
      ≤ ENNReal.ofReal (8 * K * Real.pi * ε) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have a : ∫⁻ s in upper, ‖(ch (Ub m ψ ε s) - ch (Ub m 0 ε s)) * w s‖ₑ
        ≤ ∫⁻ s in upper, ENNReal.ofReal (ch (|(|s.1| - 1/ε)| ≤ qs K ε s.2) * w s) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (w_nonneg s)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (side_sub D h0 h1 hs) (w_nonneg s))
    refine a.trans ?_
    have ms : Measurable fun s : Plane => ENNReal.ofReal (ch (|(|s.1| - 1/ε)| ≤ qs K ε s.2) * w s) :=
      ((side_measurable K ε).mul w_measurable).ennreal_ofReal
    rw [restrict_upper, lintegral_prod_symm _ ms.aemeasurable]
    have b : ∫⁻ z in Ioi (0:ℝ), ∫⁻ y : ℝ,
        ENNReal.ofReal (ch (|(|y| - 1/ε)| ≤ qs K ε z) * w (y, z))
        ≤ ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (8 * K * ε * (1 + z ^ 2)⁻¹) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz : 0 < z := hz
      refine (side_line (1/ε) (qs K ε z) ((z^2)⁻¹) (by unfold qs; positivity) (by positivity)).trans_eq ?_
      congr 1
      unfold qs
      field_simp
      ring
    refine b.trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _)
      (.of_forall fun z => by positivity), integral_const_mul, integral_univ_inv_one_add_sq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
  exact H

lemma side_limit (D : Disp m ψ K) :
    Tendsto (fun ε => ∫ s in upper, (ch (Ub m ψ ε s) - ch (Ub m 0 ε s)) * w s) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun ε : ℝ => 8 * K * Real.pi * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 8 * K * Real.pi * ε) (𝓝 0) (𝓝 (8 * K * Real.pi * 0)) :=
      tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ t
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)] with ε h0 h1
  exact side_bound D h0 (le_of_lt h1)

/-! ### The ends -/

lemma half_fubini {F : Plane → ℝ} (h : IntegrableOn F upper) :
    ∫ s in upper, F s = ∫ y, ∫ z in Ioi (0:ℝ), F (y, z) ∧
      Integrable (fun y => ∫ z in Ioi (0:ℝ), F (y, z)) := by
  rw [IntegrableOn, restrict_upper] at h
  rw [restrict_upper]
  exact ⟨integral_prod _ h, h.integral_prod_left⟩

lemma end_line (m : Plane → ℝ) (ε y : ℝ) :
    ∫ z in Ioi (0:ℝ), (ch (Ub m 0 ε (y,z)) - ch (Ub 0 0 ε (y,z))) * w (y,z)
      = ch (|y| ≤ 1/ε) * ∫ ζ in Ioi (0:ℝ), (ch (cutp (fun ζ => m (y, 1/ζ)) ε ζ)
          - ch (cutp (fun _ => 0) ε ζ)) := by
  rw [← inv_subst (fun ζ => ch (cutp (fun ζ => m (y, 1/ζ)) ε ζ) - ch (cutp (fun _ => 0) ε ζ)),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold Ub cutp w
  simp only [Pi.zero_apply, add_zero, one_div_one_div]
  by_cases h : |y| ≤ 1/ε
  · simp only [h, and_true, ch_t trivial, one_mul]
  · simp only [h, and_false]
    rw [ch_f (fun a : False => a)]; ring

theorem ends_limit (D : Disp m ψ K) {J : ℝ → ℝ}
    (hJ : ∀ y, Tendsto (fun z => m (y, z)) (𝓝[>] 0) (𝓝 (J y))) :
    Tendsto (fun ε => ∫ s in upper, (ch (Ub m 0 ε s) - ch (Ub 0 0 ε s)) * w s) (𝓝[>] 0)
      (𝓝 (∫ y, J y)) := by
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)] with ε h0 h1
    exact ⟨h0, le_of_lt h1⟩
  have int : ∀ ε : ℝ, 0 < ε ∧ ε ≤ 1 →
      IntegrableOn (fun s => (ch (Ub m 0 ε s) - ch (Ub 0 0 ε s)) * w s) upper := fun ε h => by
    simp only [sub_mul]
    exact (Ub_int D.zero h.1 h.2).sub (Ub_int D.zero' h.1 h.2)
  have T : Tendsto (fun ε => ∫ y, ∫ z in Ioi (0:ℝ),
      (ch (Ub m 0 ε (y,z)) - ch (Ub 0 0 ε (y,z))) * w (y,z)) (𝓝[>] 0) (𝓝 (∫ y, J y)) := by
    have hk (y : ℝ) : ∀ ζ > 0, |m (y, 1/ζ)| ≤ K / (1 + y^2) := fun ζ hζ =>
      (D.m_le (s := (y, 1/ζ)) (show 0 < 1/ζ by positivity)).1
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 4 * K * (1 + y^2)⁻¹)
      (small.mono fun ε h => (half_fubini (int ε h)).2.aestronglyMeasurable)
      (.of_forall fun ε => .of_forall fun y => ?_) (integrable_inv_one_add_sq.const_mul _)
      (.of_forall fun y => ?_)
    · rw [end_line, norm_mul, Real.norm_of_nonneg (ch_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ch_le _)).trans
        ((line_bound (hk y) ε).trans_eq (by ring))
    · simp only [end_line]
      have M : Measurable fun ζ : ℝ => m (y, 1/ζ) :=
        D.mm.comp (measurable_const.prodMk (measurable_id.const_div 1))
      have L := line_limit (J := J y) M (hk y) (fun ζ hζ => ?_) ?_
      · refine L.congr' ?_
        filter_upwards [inv_atTop.eventually (eventually_ge_atTop |y|)] with ε h
        rw [ch_t h, one_mul]
      · have a := (D.m_le (s := (y, 1/ζ)) (show 0 < 1/ζ by positivity)).2.2
        simp only [one_div_one_div] at a
        have := (abs_le.1 a).2
        have hζ : 0 < ζ := hζ
        linarith
      · refine (hJ y).comp ?_
        exact (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).congr fun x => (one_div x).symm
  refine T.congr' (small.mono fun ε h => (half_fubini (int ε h)).1.symm)

theorem J_integrable (D : Disp m ψ K) {J : ℝ → ℝ}
    (hJ : ∀ y, Tendsto (fun z => m (y, z)) (𝓝[>] 0) (𝓝 (J y))) : Integrable J := by
  have me : Measurable J := by
    refine measurable_of_tendsto_metrizable (f := fun (n:ℕ) y => m (y, 1/((n:ℝ)+1))) (fun n =>
      D.mm.comp (measurable_id.prodMk measurable_const)) (tendsto_pi_nhds.2 fun y => (hJ y).comp ?_)
    exact tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine (integrable_inv_one_add_sq.const_mul K).mono' me.aestronglyMeasurable (.of_forall fun y => ?_)
  refine le_of_tendsto (hJ y).norm ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (D.m_le (s := (y,z)) hz).1

/-- **Change of cutoff for the measure `dy dz / z²`.** -/
theorem cutoff_limit (D : Disp m ψ K) {J : ℝ → ℝ}
    (hJ : ∀ y, Tendsto (fun z => m (y, z)) (𝓝[>] 0) (𝓝 (J y))) :
    Tendsto (fun ε => (∫ s in upper, ch (Ub m ψ ε s) * w s) - ∫ s in upper, ch (Ub 0 0 ε s) * w s)
      (𝓝[>] 0) (𝓝 (∫ y, J y)) := by
  have H := (side_limit D).add (ends_limit D hJ)
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)] with ε h0 h1
  have i1 := Ub_int D h0 (le_of_lt h1)
  have i2 := Ub_int D.zero h0 (le_of_lt h1)
  have i3 := Ub_int D.zero' h0 (le_of_lt h1)
  simp only [sub_mul]
  rw [integral_sub i1 i2, integral_sub i2 i3]
  ring

/-- For an integrable density the cut does not matter in the limit. -/
theorem cut_exhaust (D : Disp m ψ K) {F : Plane → ℝ} (hF : IntegrableOn F upper) :
    Tendsto (fun ε => ∫ s in upper, ch (Ub m ψ ε s) * F s) (𝓝[>] 0) (𝓝 (∫ s in upper, F s)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖F s‖)
    (.of_forall fun ε => ((ch_measurable (Ub_measurable D.mm D.mψ ε)).aestronglyMeasurable).mul
      hF.aestronglyMeasurable) (.of_forall fun ε => .of_forall fun s => ?_) hF.norm ?_
  · rw [norm_mul, Real.norm_of_nonneg (ch_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ch_le _)
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  have hz : 0 < s.2 := hs
  have p : 0 < 1/s.2 - m s := by
    have := (abs_le.1 (D.m_le hs).2.2).2
    have : 0 < 1/s.2 := by positivity
    linarith
  apply tendsto_const_nhds.congr'
  filter_upwards [inv_atTop.eventually (eventually_ge_atTop (1/s.2 - m s)),
    inv_atTop.eventually (eventually_ge_atTop |s.1 + ψ s|),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)] with ε a b c
  rw [ch_t (show Ub m ψ ε s from ⟨⟨a, le_of_lt c⟩, b⟩), one_mul]

end CleanHRT.Mixed
