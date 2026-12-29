import CleanHRT.Statement

/-! Facts around the notes that the main theorem does not use.
`exact_isHRT`: the surfaces of eq. (3) are the HRT surfaces. `theorem2_full`: Theorem 2 with all four
areas those of HRT surfaces, and finite. `same_anchor`: the light-ray surface has the anchor of the HRT
surface. `apart`: at a fixed positive tilt each single area with a removed or added tooth moves away from
its null-plane value without bound as the cutoff is removed; only the combination in `Δ` converges. -/
open MeasureTheory Filter Topology Set
noncomputable section
open scoped ContDiff
namespace CleanHRT.Extra
variable {g : Fin 4 → ℝ → ℝ}

/-- the exact surfaces of eq. (3) are HRT surfaces (used silently by the notes, not stated in Theorem2) -/
theorem exact_isHRT (hg : Teeth g) : ∃ h₁ > 0, ∀ h ∈ Ioo (0:ℝ) h₁, ∀ I : Finset (Fin 4), {0,1} ⊆ I →
    IsHRT (edge g h 0 I) (exactSurface g h I) ∧
    ∀ S, IsCandidate (edge g h 0 I) S → ∀ ε, S.area ε = (exactSurface g h I).area ε := by
  obtain ⟨_, _, L⟩ := linBounds g hg
  obtain ⟨C, _, R₀, a, a0, H⟩ := graphData hg L
  obtain ⟨b, b0, K⟩ := exact_null_graph g hg
  refine ⟨min a b, lt_min a0 b0, fun h hh I hI => ?_⟩
  have c := K h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ I hI
  obtain ⟨_, f, F⟩ := (H h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩).2 0 ⟨le_rfl, zero_le_one⟩ I
  exact ⟨⟨c, fun S' hS' η _ => .of_forall fun ε => by rw [F.area _ c, F.area _ hS']; exact le_self_add⟩,
    fun S hS ε => by rw [F.area _ c, F.area _ hS]⟩

/-- Theorem 2 as the notes state it: all four areas are those of HRT surfaces, and finite. -/
theorem theorem2_full (hg : Teeth g) : ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0:ℝ) h₁,
    ∀ C ∈ ({{2}, {3}, {2, 3}} : Finset (Finset (Fin 4))), ∀ S : Finset (Fin 4) → Surface,
    (∀ I, (I ∈ regions ∨ {0,1} ⊆ I) → IsHRT (edge g h 0 I) (S I)) →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ((S (insert 0 C)).area ε ≠ ⊤ ∧ (S (insert 1 C)).area ε ≠ ⊤ ∧ (S C).area ε ≠ ⊤ ∧
      (S ({0,1} ∪ C)).area ε ≠ ⊤) ∧
      |((S (insert 0 C)).area ε).toReal + ((S (insert 1 C)).area ε).toReal
          - ((S C).area ε).toReal - ((S ({0, 1} ∪ C)).area ε).toReal
        - h ^ 2 * ∫ s in upper, ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h C) s / s.2 ^ 2| ≤ η * h ^ 4 := by
  intro η hη
  obtain ⟨a, a0, A⟩ := theorem2 g hg (hrtGraphsExist hg) η hη
  obtain ⟨b, b0, B⟩ := theorem1 g hg (hrtGraphsExist hg) η hη
  obtain ⟨c, c0, E⟩ := exact_isHRT hg
  refine ⟨min a (min b c), lt_min a0 (lt_min b0 c0), fun h hh C hC S hS => ?_⟩
  obtain ⟨h0, h1⟩ := hh
  simp only [lt_min_iff] at h1
  have hR : ∀ I ∈ regions, IsHRT (edge g h 0 I) (S I) := fun I hI => hS I (.inl hI)
  have m : insert 0 C ∈ regions ∧ insert 1 C ∈ regions ∧ C ∈ regions ∧ ({0,1} : Finset (Fin 4)) ∈ regions := by
    simp at hC; rcases hC with rfl | rfl | rfl <;> simp [regions]
  have sub : ({0,1} : Finset (Fin 4)) ⊆ {0,1} ∪ C := Finset.subset_union_left
  have e := (E h ⟨h0, h1.2.2⟩ _ sub).2 _ (hS _ (.inr sub)).1
  have e' := (E h ⟨h0, h1.2.2⟩ {0,1} (Finset.Subset.refl _)).2 _ (hR _ m.2.2.2).1
  filter_upwards [A h ⟨h0, h1.1⟩ C hC S hR, B h ⟨h0, h1.2.1⟩ _ m.1 _ (hR _ m.1),
    B h ⟨h0, h1.2.1⟩ _ m.2.1 _ (hR _ m.2.1), B h ⟨h0, h1.2.1⟩ _ m.2.2.1 _ (hR _ m.2.2.1),
    B h ⟨h0, h1.2.1⟩ _ m.2.2.2 _ (hR _ m.2.2.2)] with ε t u v w x
  refine ⟨⟨u.1, v.1, w.1, ?_⟩, by rw [e]; exact t⟩
  rw [e, exactSurface_area hg h _ {0,1} ε, ← e']; exact x.1

/-- the half of Theorem 1 that `Theorem1` leaves out: the light-ray surface has the anchor of the HRT surface -/
theorem same_anchor (hg : Teeth g) (h : ℝ) (I : Finset (Fin 4)) (y : ℝ) :
    Tendsto (fun z : ℝ => nullPoint (baseGraph g h I) (affineShift g h I (y,z)) (y,z)) (𝓝[>] 0)
      (𝓝 (ofUV (uEdge g h 0 I y) (vEdge g h 0 I y) y 0)) := by
  obtain ⟨δ, C, L⟩ := linBounds g hg
  have cf {a : ℝ → ℝ} (l : LinB a δ C) : ContDiff ℝ 2 (ext a) := ext_contDiff l.smooth l.compact
  have line : Continuous fun z : ℝ => ((y, z) : Plane) := Continuous.prodMk_right y
  have lim {F : Plane → ℝ} (hF : Continuous F) : Tendsto (fun z : ℝ => F (y,z)) (𝓝[>] 0) (𝓝 (F (y,0))) :=
    ((hF.comp line).tendsto 0).mono_left nhdsWithin_le_nhds
  have z0 : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have sq0 {F : ℝ → ℝ} (K : ℝ) (hF : ∀ z > 0, z < 1 → |F z| ≤ K * z) : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using z0.const_mul K)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one' ℝ))] with z a b using hF z a b
  have lA := lim (F := affineShift g h I) (continuous_const.mul (cf (L.rem I)).continuous)
  have lf := lim (F := baseGraph g h I) (continuous_const.mul (cf (L.add I)).continuous)
  have cb : ContDiff ℝ 2 (baseGraph g h I) := contDiff_const.mul (cf (L.add I))
  have lp (i) := lim (F := pd i (baseGraph g h I))
    ((cb.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have M : Tendsto (fun z : ℝ => z * Mixed.mm g h I (y,z)) (𝓝[>] 0) (𝓝 0) := by
    refine sq0 (h ^ 2 * C ^ 2) fun z hz _ => ?_
    have b := Mixed.mm_bound L h I (s := (y,z)) hz
    rw [abs_mul, abs_of_pos hz, mul_comm]
    gcongr
    exact b.trans (div_le_self (by positivity) (one_le_pow₀ (one_le_rho _)))
  have den : Tendsto (fun z : ℝ => (1 - z * Mixed.mm g h I (y,z))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (M.const_sub 1).inv₀ (by norm_num)
  have ce : (fun z : ℝ => affineShift g h I (y,z) * (1 - z * Mixed.mm g h I (y,z))⁻¹) =ᶠ[𝓝[>] 0]
      fun z => affineShift g h I (y,z) / (1 - pd 1 (baseGraph g h I) (y,z) / (2 * z) * affineShift g h I (y,z)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have := Mixed.bl_eq L h I (s := (y,z)) hz
    simp only at this
    rw [this, div_eq_mul_inv]
  have c0 := (lA.mul den).congr' ce
  rw [mul_one] at c0
  have p1 : pd 1 (baseGraph g h I) (y,0) = 0 := by
    refine tendsto_nhds_unique (lp 1) (sq0 (|h| * C) fun z hz _ => ?_)
    have b := (L.add I).dz (y,z) hz
    rw [Mixed.pd_base L, abs_mul, abs_neg, mul_assoc]
    gcongr
    exact b.trans (div_le_self (mul_nonneg L.C0 (le_of_lt hz)) (one_le_pow₀ (one_le_rho _)))
  have p0 : affineShift g h I (y,0) * pd 0 (baseGraph g h I) (y,0) = 0 := by
    refine tendsto_nhds_unique (lA.mul (lp 0)) (sq0 (|h| * |h| * C ^ 2) fun z hz h1 => ?_)
    have b := Mixed.AdY L I (s := (y,z)) hz
    rw [Mixed.pd_base L, affineShift, abs_mul, abs_mul, abs_mul, abs_neg]
    calc _ = |h| * |h| * (|ext (removed g I) (y,z)| * |pd 0 (ext (added g I)) (y,z)|) := by ring
      _ ≤ |h| * |h| * (C ^ 2 * z) := by
        have hz : 0 < z := hz
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine b.trans ((div_le_self (by positivity) (one_le_pow₀ (one_le_rho _))).trans ?_)
        exact mul_le_mul_of_nonneg_left (show z ^ 2 ≤ z by nlinarith) (sq_nonneg C)
      _ = _ := by ring
  have b1 : affineShift g h I (y,0) = vEdge g h 0 I y := by
    simp [affineShift, vEdge, ext_boundary]
  have b2 : baseGraph g h I (y,0) = uEdge g h 0 I y := by simp [baseGraph, uEdge, ext_boundary]
  have U := lf.add (c0.mul ((((lp 0).pow 2).add ((lp 1).pow 2)).div_const 4))
  have Y := (c0.mul ((lp 0).div_const 2)).const_add y
  have Z := z0.add (c0.mul ((lp 1).div_const 2))
  have e1 : baseGraph g h I (y,0) + affineShift g h I (y,0) * ((pd 0 (baseGraph g h I) (y,0) ^ 2
      + pd 1 (baseGraph g h I) (y,0) ^ 2) / 4) = uEdge g h 0 I y := by
    rw [p1, b2]; linear_combination (pd 0 (baseGraph g h I) (y,0) / 4) * p0
  have e2 : y + affineShift g h I (y,0) * (pd 0 (baseGraph g h I) (y,0) / 2) = y := by linear_combination p0 / 2
  have e3 : 0 + affineShift g h I (y,0) * (pd 1 (baseGraph g h I) (y,0) / 2) = 0 := by rw [p1]; ring
  rw [e1] at U; rw [e2] at Y; rw [e3] at Z; rw [b1] at c0
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact (U.add c0).div_const 2
  · exact (c0.sub U).div_const 2
  · exact Y
  · exact Z
open Slope TiltAux FluxAux

/-- the area density of the linear graph grows with the tilt -/
lemma gain {h τ r1 r2 a1 a2 : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (x : Small (h*(τ*r1-a1)) (h*(τ*a1-r1)) (h*(τ*r2-a2)) (h*(τ*a2-r2)))
    (y : Small (h*(0*r1-a1)) (h*(0*a1-r1)) (h*(0*r2-a2)) (h*(0*a2-r2))) :
    h^2*τ/5*(r1^2+r2^2+a1^2+a2^2) ≤
      G (h*(τ*r1-a1)) (h*(τ*a1-r1)) (h*(τ*r2-a2)) (h*(τ*a2-r2)) -
      G (h*(0*r1-a1)) (h*(0*a1-r1)) (h*(0*r2-a2)) (h*(0*a2-r2)) := by
  obtain ⟨x1, x2, x3⟩ := x.G_bounds
  obtain ⟨y1, y2, y3⟩ := y.G_bounds
  set u := G (h*(τ*r1-a1)) (h*(τ*a1-r1)) (h*(τ*r2-a2)) (h*(τ*a2-r2))
  set v := G (h*(0*r1-a1)) (h*(0*a1-r1)) (h*(0*r2-a2)) (h*(0*a2-r2))
  set N := r1^2+r2^2+a1^2+a2^2 with hN
  have N0 : 0 ≤ N := by positivity
  have c1 : cr (h*(τ*r1-a1)) (h*(τ*a1-r1)) (h*(τ*r2-a2)) (h*(τ*a2-r2)) = h^2*(τ^2-1)*(r1*a2-r2*a1) := by
    unfold cr; ring
  have c2 : cr (h*(0*r1-a1)) (h*(0*a1-r1)) (h*(0*r2-a2)) (h*(0*a2-r2)) = -h^2*(r1*a2-r2*a1) := by
    unfold cr; ring
  rw [c1] at x3; rw [c2] at y3
  have dot : 2*(r1*a1+r2*a2) ≤ N := by rw [hN]; nlinarith [sq_nonneg (r1-a1), sq_nonneg (r2-a2)]
  have q : 0 ≤ (h^2*(r1*a2-r2*a1))^2*(1-(1-τ^2)^2) := by
    refine mul_nonneg (sq_nonneg _) ?_
    have : 0 ≤ τ^2 := sq_nonneg _
    have : τ^2 ≤ 1 := pow_le_one₀ t0 t1
    nlinarith
  have key : h^2*τ*N/2 ≤ (u-v)*(u+v) := by
    have e : (u-v)*(u+v) = h^2*τ*N - h^2*τ^2*(r1*a1+r2*a2) + (h^2*(r1*a2-r2*a1))^2*(1-(1-τ^2)^2)/4 := by
      rw [hN]; linear_combination x3 - y3
    have b : h^2*τ^2*(r1*a1+r2*a2) ≤ h^2*τ*N/2 := by
      have h1 : τ^2 ≤ τ := by nlinarith
      calc h^2*τ^2*(r1*a1+r2*a2) ≤ h^2*τ^2*(N/2) := by gcongr; linarith
        _ ≤ h^2*τ*(N/2) := by gcongr
        _ = _ := by ring
    rw [e]; linarith
  have uv : 0 ≤ u - v := by
    by_contra hc
    have : (u-v)*(u+v) < 0 := mul_neg_of_neg_of_pos (not_le.1 hc) (by linarith)
    have : 0 ≤ h^2*τ*N/2 := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (show u+v ≤ 204/100 by linarith) uv, (by positivity : 0 ≤ h^2*τ*N)]

lemma slope_ne {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hne : ∃ y, a y ≠ 0) :
    ∃ y, pd 0 (ext a) (y,0) ≠ 0 := by
  by_contra H
  push Not at H
  have d : ∀ y, deriv a y = 0 := fun y => by
    have e := H y
    rw [(pd_ext ha hc).1] at e
    have := ext_boundary (deriv a) y
    rw [ext_eq] at this
    exact this.symm.trans e
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hc.isCompact.ne_univ
  exact hy ((is_const_of_deriv_eq_zero (ha.differentiable (by simp)) d y x).trans
    (image_eq_zero_of_notMem_tsupport hx))

/-- **Each single entropy moves away from its null-plane value.** At fixed small height and fixed tilt
`τ > 0`, for every region with a removed or added tooth, the area of the HRT surface at tilt `τ`
minus that at tilt zero tends to infinity as the cutoff is removed. -/
theorem apart (hg : Teeth g) : ∃ h₁ > 0, ∀ h ∈ Ioo (0:ℝ) h₁, ∀ τ ∈ Ioc (0:ℝ) 1, ∀ I : Finset (Fin 4),
    ((∃ y, removed g I y ≠ 0) ∨ ∃ y, added g I y ≠ 0) → ∀ S S', IsCandidate (edge g h τ I) S →
    IsCandidate (edge g h 0 I) S' →
    Tendsto (fun ε => (S.area ε).toReal - (S'.area ε).toReal) (𝓝[>] 0) atTop := by
  obtain ⟨δ, C₀, L⟩ := linBounds g hg
  obtain ⟨C, _, R₀, a, a0, H⟩ := graphData hg L
  refine ⟨a, a0, fun h hh τ hτ I hne S S' hS hS' => ?_⟩
  have h0 := hh.1
  have t0 := hτ.1
  obtain ⟨ch, H⟩ := H h hh
  obtain ⟨L1, f, F⟩ := H τ ⟨t0.le, hτ.2⟩ I
  obtain ⟨L2, f', F'⟩ := H 0 ⟨le_rfl, zero_le_one⟩ I
  have T1 := area_limit hg boxFlux ch L1 F
  have T2 := area_limit hg boxFlux ch L2 F'
  let Fd : Plane → ℝ := fun s => area (grad (linear g h τ I) s)/s.2^2 - area (grad (linear g h 0 I) s)/s.2^2
  have cont (τ) : ContinuousOn (fun s => area (grad (linear g h τ I) s)/s.2^2) CleanHRT.upper :=
    over_z (area_cont.comp_continuousOn (grad_cont (linear_smooth hg h τ I).contDiffOn))
  -- pointwise gain
  have pt : ∀ s ∈ CleanHRT.upper, h^2*τ/5*(pd 0 (ext (removed g I)) s^2 + pd 0 (ext (added g I)) s^2)/s.2^2 ≤ Fd s := by
    intro s hs
    have g1 := grad_pd ((linear_smooth hg h τ I).differentiable (by norm_num) s)
    have g2 := grad_pd ((linear_smooth hg h 0 I).differentiable (by norm_num) s)
    have s1 := (bounds hg ch L1 F s hs).2.1
    have s2 := (bounds hg ch L2 F' s hs).2.1
    simp only [F1.LP_pdu L, F1.LP_pdv L] at g1 g2
    rw [g1] at s1; rw [g2] at s2
    have k := gain t0.le hτ.2 s1 s2
    show _ ≤ area (grad (linear g h τ I) s)/s.2^2 - area (grad (linear g h 0 I) s)/s.2^2
    rw [← sub_div, g1, g2]
    refine div_le_div_of_nonneg_right (le_trans ?_ k) (sq_nonneg _)
    have : 0 ≤ h^2*τ/5 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ this
    nlinarith [sq_nonneg (pd 1 (ext (removed g I)) s), sq_nonneg (pd 1 (ext (added g I)) s)]
  -- a point where a slope along the edge is not zero
  let q : Plane → ℝ := fun s => pd 0 (ext (removed g I)) s^2 + pd 0 (ext (added g I)) s^2
  have qc : Continuous q := by
    have c {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) : Continuous (pd 0 (ext b)) :=
      ((ext_contDiff hb hc).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact ((c (L.rem I).smooth (L.rem I).compact).pow 2).add ((c (L.add I).smooth (L.add I).compact).pow 2)
  obtain ⟨y0, hy0⟩ : ∃ y0, 0 < q (y0,0) := by
    rcases hne with hn | hn
    · obtain ⟨y, hy⟩ := slope_ne (L.rem I).smooth (L.rem I).compact hn
      exact ⟨y, by have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this; exact add_pos_of_pos_of_nonneg this (sq_nonneg _)⟩
    · obtain ⟨y, hy⟩ := slope_ne (L.add I).smooth (L.add I).compact hn
      exact ⟨y, by have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this; exact add_pos_of_nonneg_of_pos (sq_nonneg _) this⟩
  set k := q (y0,0)/2 with hk
  have k0 : 0 < k := by positivity
  obtain ⟨r', r'0, hr'⟩ := Metric.eventually_nhds_iff.1 (qc.continuousAt.eventually (lt_mem_nhds (show k < q (y0,0) by linarith)))
  set r := r'/2 with hr
  have r0 : 0 < r := by positivity
  have near : ∀ s : Plane, |s.1 - y0| ≤ r → |s.2| ≤ r → k ≤ q s := fun s h1 h2 => (hr' (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith) (by linarith))).le
  -- the integral over the box
  have low : ∀ᶠ ε in 𝓝[>] (0:ℝ), h^2*τ/10*k*r*(1/ε) ≤ ∫ s in generatorBox ε, Fd s := by
    have T : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by simpa only [one_div] using tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < r/2 by positivity)),
      T.eventually (eventually_ge_atTop (|y0| + r)), T.eventually (eventually_ge_atTop r)] with ε e0 e1 e2 e3
    have e0 : 0 < ε := e0
    let Q : Set Plane := Icc (y0-r) (y0+r) ×ˢ Icc ε (2*ε)
    have Qm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have Qs : Q ⊆ generatorBox ε := by
      rintro ⟨y, z⟩ ⟨⟨a1, a2⟩, b1, b2⟩
      simp only at a1 a2 b1 b2
      refine ⟨b1, by show z ≤ 1/ε; linarith, ?_⟩
      show |y| ≤ 1/ε
      have := abs_le.1 (le_refl |y0|)
      rw [abs_le]; constructor <;> linarith
    have int : IntegrableOn Fd (generatorBox ε) := box_integrable e0 ((cont τ).sub (cont 0))
    have pos : ∀ s ∈ generatorBox ε, 0 ≤ Fd s := fun s hs =>
      le_trans (by positivity) (pt s (box_upper e0 hs))
    have vol : volume.real Q = 2*r*ε := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    have fin : volume Q ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    have c1 : h^2*τ/5*k/(2*ε)^2 * volume.real Q ≤ ∫ s in Q, Fd s := by
      refine setIntegral_ge_of_const_le_real Qm fin (fun s hs => ?_) (int.mono_set Qs)
      have hz : ε ≤ s.2 := hs.2.1
      have hz' : s.2 ≤ 2*ε := hs.2.2
      have zp : 0 < s.2 := by linarith
      refine le_trans ?_ (pt s zp)
      have nq : k ≤ q s := near s (by rw [abs_le]; constructor <;> linarith [hs.1.1, hs.1.2])
        (by rw [abs_of_pos zp]; linarith)
      have : 0 ≤ h^2*τ/5 := by positivity
      calc h^2*τ/5*k/(2*ε)^2 ≤ h^2*τ/5*k/s.2^2 := by gcongr
        _ ≤ h^2*τ/5*q s/s.2^2 := by gcongr
    have c2 : ∫ s in Q, Fd s ≤ ∫ s in generatorBox ε, Fd s :=
      setIntegral_mono_set int ((ae_restrict_mem (box_compact ε).measurableSet).mono pos) (.of_forall Qs)
    refine le_trans (le_of_eq ?_) (c1.trans c2)
    rw [vol]; field_simp; ring
  have DT : Tendsto (fun ε => ∫ s in generatorBox ε, Fd s) (𝓝[>] 0) atTop := by
    have T : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by simpa only [one_div] using tendsto_inv_nhdsGT_zero
    exact tendsto_atTop_mono' _ low (T.const_mul_atTop (by positivity))
  refine ((T1.sub T2).add_atTop DT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε e0
  have e0 : 0 < ε := e0
  rw [F.area S hS, F'.area S' hS']
  have : ∫ s in generatorBox ε, Fd s = (∫ s in generatorBox ε, area (grad (linear g h τ I) s)/s.2^2)
      - ∫ s in generatorBox ε, area (grad (linear g h 0 I) s)/s.2^2 :=
    integral_sub (box_integrable e0 (cont τ)) (box_integrable e0 (cont 0))
  rw [this]; ring
end CleanHRT.Extra
#print axioms CleanHRT.Extra.exact_isHRT
#print axioms CleanHRT.Extra.theorem2_full
#print axioms CleanHRT.Extra.same_anchor
#print axioms CleanHRT.Extra.apart
