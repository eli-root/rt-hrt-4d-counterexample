import CleanExist.Main
open MeasureTheory Filter Topology Set CleanHRT
open scoped ContDiff
noncomputable section
namespace Aud

/-- four genuine bumps of height 1, centred at 0, 10, 20, 30 -/
def bmp (i : Fin 4) : ContDiffBump (10 * (i : ℝ)) := ⟨1, 2, one_pos, one_lt_two⟩
def g0 (i : Fin 4) (y : ℝ) : ℝ := bmp i y

theorem g0_teeth : Teeth g0 where
  smooth i := (bmp i).contDiff
  compact i := (bmp i).hasCompactSupport
  nonneg i _ := (bmp i).nonneg
  le_one i _ := (bmp i).le_one
  separated := by
    intro i j hij
    have e : ∀ i, tsupport (g0 i) = Metric.closedBall (10 * (i : ℝ)) 2 := fun i => (bmp i).tsupport_eq
    show Disjoint (tsupport (g0 i)) (tsupport (g0 j))
    rw [e, e]
    apply Metric.closedBall_disjoint_closedBall
    rw [Real.dist_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (norm_num [abs_of_pos, abs_of_neg])

theorem g0_one (i : Fin 4) : g0 i (10 * i) = 1 :=
  (bmp i).one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [bmp]))

/-- unconditional: HRT surfaces exist for these teeth, all ten regions, zero and positive tilt -/
theorem hrt_exists : ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ τ₁ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₁,
    ∀ I ∈ regions, ∃ f, GoodGraph g0 h τ I f ∧ IsHRT (edge g0 h τ I) (graphSurface f) :=
  (hrtGraphsExist g0_teeth).exists_hrt g0_teeth

/-- `IsExtremal` is not automatic: the spacelike tilted plane `u = z/20, v = 0` fails it. -/
def tilt (s : Plane) : ℝ × ℝ := (s.2 / 20, 0)
lemma tilt_fd (s : Plane) : HasFDerivAt tilt
    (((1/20 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) s := by
  have : HasFDerivAt (fun s : Plane => s.2 / 20) ((1/20 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) s := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := s)).const_mul (1/20 : ℝ)
    refine this.congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp; ring
  exact this.prodMk (hasFDerivAt_const _ _)
lemma tilt_surf : IsSpacelikeSurface (graphSurface tilt) := by
  refine isSpacelikeSurface_graph (by unfold tilt; fun_prop) fun s _ => ?_
  rw [(tilt_fd s).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have h2 : |w.2| ≤ ‖w‖ := norm_snd_le w
  have h0 := norm_nonneg w
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [ContinuousLinearMap.prod_apply]; simp [abs_mul]; linarith [abs_nonneg w.2]
  · simp only [ContinuousLinearMap.prod_apply]; simp
theorem tilt_not_extremal : ¬ IsExtremal (graphSurface tilt) := by
  intro h
  obtain ⟨b, hb⟩ := patchEq _ tilt_surf h 0 (0, 1) (by simp [graphSurface, CleanHRT.upper])
  have hd := (tilt_fd (0, 1)).differentiableAt
  have e : (graphSurface tilt).φ 0 = fun s => ofUV (tilt s).1 (tilt s).2 s.1 s.2 := rfl
  have fd : ∀ s w, fderiv ℝ (fun s => ofUV (tilt s).1 (tilt s).2 s.1 s.2) s w = ofUV (w.2/20) 0 w.1 w.2 := by
    intro s w
    rw [ofUV_hasFDerivAt (tilt_fd s).differentiableAt, (tilt_fd s).fderiv]
    simp; ring_nf
  have comp : ∀ μ i s, pd i (fun s' => (graphSurface tilt).φ 0 s' μ) s
      = ofUV ((pbasis i).2/20) 0 (pbasis i).1 (pbasis i).2 μ := by
    intro μ i s
    rw [e]
    have hD : DifferentiableAt ℝ (fun s => ofUV (tilt s).1 (tilt s).2 s.1 s.2) s := by
      have : ContDiff ℝ 1 (fun s => ofUV (tilt s).1 (tilt s).2 s.1 s.2) := by
        rw [contDiff_pi]; intro i; unfold tilt ofUV; fin_cases i <;> simp <;> fun_prop
      exact (this.differentiable (by norm_num)) s
    rw [← fd s (pbasis i)]
    exact Extremal.pd_comp hD i μ
  have dd0 : ∀ μ i j s, ddc ((graphSurface tilt).φ 0) μ i j s = 0 := by
    intro μ i j s
    unfold ddc
    have : pd j (fun s' => (graphSurface tilt).φ 0 s' μ) = fun _ => ofUV ((pbasis j).2/20) 0 (pbasis j).1 (pbasis j).2 μ :=
      funext fun s => comp μ j s
    rw [this]; simp [pd]
  have h0 := hb 0
  have h3 := hb 3
  simp only [dd0, comp] at h0 h3
  have f00 : fgram ((graphSurface tilt).φ 0) (0,1) 0 0 = 1 := by
    simp only [fgram, e, fd]; simp [mink_ofUV, pbasis]
  have f01 : fgram ((graphSurface tilt).φ 0) (0,1) 0 1 = 0 := by
    simp only [fgram, e, fd]; simp [mink_ofUV, pbasis]
  have f11 : fgram ((graphSurface tilt).φ 0) (0,1) 1 1 = 1 := by
    simp only [fgram, e, fd]; simp [mink_ofUV, pbasis]
  have z3 : (graphSurface tilt).φ 0 (0,1) 3 = 1 := by simp [e, ofUV]
  rw [fdet, f00, f01, f11, z3] at h3
  simp [pbasis, ofUV] at h0 h3
  linarith

/-- area element of a graph of slope ≤ 1/10 is between `1/(2z²)` and `2/z²` -/
lemma dens_bd {f : Plane → ℝ × ℝ} (hf : ContDiffOn ℝ 2 f CleanHRT.upper)
    (hs : ∀ s ∈ CleanHRT.upper, ‖fderiv ℝ f s‖ ≤ 1 / 10) {s : Plane} (h : s ∈ CleanHRT.upper) :
    1 / 2 / s.2 ^ 2 ≤ areaDensity ((graphSurface f).φ 0) s ∧
      areaDensity ((graphSurface f).φ 0) s ≤ 2 / s.2 ^ 2 := by
  have hd : DifferentiableAt ℝ f s :=
    (hf.contDiffAt (isOpen_upper.mem_nhds h)).differentiableAt (by norm_num)
  have hz : 0 < s.2 := h
  have b : ∀ w : Plane, ‖w‖ ≤ 1 → |(fderiv ℝ f s w).1| ≤ 1 / 10 ∧ |(fderiv ℝ f s w).2| ≤ 1 / 10 := by
    intro w hw
    have h1 : ‖fderiv ℝ f s w‖ ≤ 1 / 10 := by
      calc _ ≤ ‖fderiv ℝ f s‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 / 10 * 1 := mul_le_mul (hs s h) hw (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
  obtain ⟨a1, a2⟩ := b (1, 0) (by simp [Prod.norm_def])
  obtain ⟨a3, a4⟩ := b (0, 1) (by simp [Prod.norm_def])
  have e := areaDensity_graph hd hz
  change areaDensity ((graphSurface f).φ 0) s = _ at e
  rw [e]
  generalize (fderiv ℝ f s (1, 0)).1 = p1 at *
  generalize (fderiv ℝ f s (1, 0)).2 = q1 at *
  generalize (fderiv ℝ f s (0, 1)).1 = p2 at *
  generalize (fderiv ℝ f s (0, 1)).2 = q2 at *
  have m : ∀ x y : ℝ, |x| ≤ 1 / 10 → |y| ≤ 1 / 10 → |x * y| ≤ 1 / 100 := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have c1 := abs_le.1 (m _ _ a1 a2); have c2 := abs_le.1 (m _ _ a3 a4)
  have c3 := abs_le.1 (m _ _ a1 a4); have c4 := abs_le.1 (m _ _ a3 a2)
  constructor
  · gcongr
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  · gcongr
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith [sq_nonneg (p1 * q2 - p2 * q1)]

/-- at every cutoff `0 < ε < 1` the area of such a graph is finite and not zero -/
theorem area_finite_pos {f : Plane → ℝ × ℝ} (hf : ContDiffOn ℝ 2 f CleanHRT.upper)
    (hs : ∀ s ∈ CleanHRT.upper, ‖fderiv ℝ f s‖ ≤ 1 / 10) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (graphSurface f).area ε ≠ ⊤ ∧ (graphSurface f).area ε ≠ 0 := by
  have e : ∀ n, (graphSurface f).D' n ∩ (graphSurface f).φ n ⁻¹' cutoffBox ε
      = if n = 0 then Icc (-(1/ε)) (1/ε) ×ˢ Icc ε (1/ε) else ∅ := by
    intro n; ext s
    by_cases hn : n = 0
    · simp only [hn, graphSurface, ite_true, cutoffBox, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        mem_prod, mem_Icc, CleanHRT.upper, abs_le]
      simp only [ofUV]
      constructor
      · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨by simpa using d, by simpa using e⟩, by simpa using b, by simpa using c⟩
      · rintro ⟨⟨d, e⟩, b, c⟩
        exact ⟨h0.trans_le b, by simpa using b, by simpa using c, by simpa using d, by simpa using e⟩
    · simp [hn, graphSurface]
  have ha : (graphSurface f).area ε = ∫⁻ s in Icc (-(1/ε)) (1/ε) ×ˢ Icc ε (1/ε),
      ENNReal.ofReal (areaDensity ((graphSurface f).φ 0) s) := by
    unfold Surface.area
    rw [tsum_eq_single 0 (fun n hn => by rw [e n]; simp [hn]), e 0]; simp
  have hm : MeasurableSet (Icc (-(1/ε)) (1/ε) ×ˢ Icc ε (1/ε) : Set Plane) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hi : 0 < 1 / ε := by positivity
  have hlt : ε < 1 / ε := by rw [lt_div_iff₀ h0]; nlinarith
  have hv : volume (Icc (-(1/ε)) (1/ε) ×ˢ Icc ε (1/ε) : Set Plane)
      = ENNReal.ofReal (1/ε - -(1/ε)) * ENNReal.ofReal (1/ε - ε) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [ha]
  constructor
  · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (2 / ε ^ 2)) hm
      fun s hs' => ENNReal.ofReal_le_ofReal ?_)
    · rw [setLIntegral_const, hv]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    · have hz : ε ≤ s.2 := hs'.2.1
      refine (dens_bd hf hs (h0.trans_le hz : (0:ℝ) < s.2)).2.trans ?_
      gcongr
  · refine ne_of_gt (lt_of_lt_of_le ?_ (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (1/2 / (1/ε) ^ 2)) hm
      fun s hs' => ENNReal.ofReal_le_ofReal ?_))
    · rw [setLIntegral_const, hv]
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (mul_ne_zero ?_ ?_)
      · exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
      · exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    · have hz : ε ≤ s.2 := hs'.2.1
      have hz' : s.2 ≤ 1 / ε := hs'.2.2
      have hz0 : 0 < s.2 := h0.trans_le hz
      refine le_trans ?_ (dens_bd hf hs hz0).1
      gcongr

/-- the least-area statement is uniqueness: for given teeth and small `h`, any two candidates for one
edge have the same points and the same area at every cutoff -/
theorem candidates_equal {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) : ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀,
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ I, (∃ S, IsCandidate (edge g h τ I) S) ∧
      ∀ S S', IsCandidate (edge g h τ I) S → IsCandidate (edge g h τ I) S' →
        S.carrier = S'.carrier ∧ ∀ ε, S.area ε = S'.area ε := by
  obtain ⟨C, _, h₀, h0, H⟩ := smallGraphs hg
  refine ⟨h₀, h0, fun h hh τ hτ I => ?_⟩
  obtain ⟨hC, H⟩ := H h hh
  obtain ⟨f, h1, h2, h3, h4⟩ := H τ hτ I
  have hd := h1.smooth.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  refine ⟨⟨_, GoodGraph.isCandidate hg ⟨h1.smooth, h2, h1.slope hC, C * h, h3⟩⟩, fun S S' hS hS' => ?_⟩
  refine ⟨(h4 S hS).trans (h4 S' hS').symm, fun ε => ?_⟩
  rw [area_eq_of_carrier hd hS.surface (h4 S hS), area_eq_of_carrier hd hS'.surface (h4 S' hS')]

/-- the solutions are not the flat surface: over tooth 3 the graph for `{2}` leaves `x = t = 0` -/
theorem not_flat : ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ f, GoodGraph g0 h 0 {2} f →
    ∃ s ∈ CleanHRT.upper, f s ≠ 0 := by
  refine ⟨1, one_pos, fun h hh f hf => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨M, hM⟩ := hf.tame
  have e : uEdge g0 h 0 {2} 20 = -h := by
    have h2 : g0 2 20 = 1 := by have := g0_one 2; norm_num at this; exact this
    simp [uEdge, add_eq, h2]
  have key : ∀ z : ℝ, 0 < z → h ≤ |M| * z ^ 2 * (1 + z ^ 2) ^ 2 := fun z hz => by
    have h1 := (hM (20, z) hz).1
    rw [hc _ hz, zero_sub, norm_neg] at h1
    have h2 := (norm_fst_le _).trans h1
    simp only [edgeExt, e, Real.norm_eq_abs] at h2
    rw [abs_div, abs_neg, abs_of_pos hh.1, abs_of_pos (by positivity : (0:ℝ) < (1 + z ^ 2) ^ 2),
      div_le_iff₀ (by positivity)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_right (le_abs_self M) (endWeight_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (endWeight_le _) (abs_nonneg _))
  have hl : Tendsto (fun z : ℝ => |M| * z ^ 2 * (1 + z ^ 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun z : ℝ => |M| * z ^ 2 * (1 + z ^ 2) ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with z hz using key z hz)
  linarith [hh.1]

#print axioms area_finite_pos
#print axioms candidates_equal
#print axioms not_flat
#print axioms g0_teeth
#print axioms hrt_exists
#print axioms tilt_not_extremal
end Aud
