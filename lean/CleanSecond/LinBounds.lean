import CleanSecond.LinBoundsC

/-! `LinBounds`: all bounds for the linear extensions of the teeth, with one constant. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace LB

variable {a : ℝ → ℝ}

/-- Off the support `z⁻² Φ_z` is an integral that stays regular at `z = 0`. -/
lemma bq_eq (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {s : Plane} (hs : s ∈ upper) :
    bq a s / s.2 = ∫ x, -(2/Real.pi) * (deriv a x * ((s.1-x) * ((s.2^2+(s.1-x)^2)^2)⁻¹)) := by
  have hz : 0 < s.2 := hs
  have h := Measure.integral_comp_mul_left
    (fun t => (fun x => -(2/Real.pi) * (deriv a x * ((s.1-x) * ((s.2^2+(s.1-x)^2)^2)⁻¹))) (s.1-t)) s.2
  rw [integral_sub_left_eq_self (fun x => -(2/Real.pi) * (deriv a x * ((s.1-x) * ((s.2^2+(s.1-x)^2)^2)⁻¹))),
    abs_of_pos (inv_pos.2 hz), smul_eq_mul] at h
  rw [bq, (pd_ext ha hc).2]
  change -(∫ r, r * P r * deriv a (s.1-s.2*r)) / s.2 / s.2 = _
  have e : ∀ r, -(2/Real.pi) * (deriv a (s.1-s.2*r) * ((s.1-(s.1-s.2*r)) *
      ((s.2^2+(s.1-(s.1-s.2*r))^2)^2)⁻¹)) = -(s.2^3)⁻¹ * (r * P r * deriv a (s.1-s.2*r)) := by
    intro r
    have := Real.pi_pos.ne'
    have e1 : s.2^2+(s.1-(s.1-s.2*r))^2 = s.2^2*(1+r^2) := by ring
    rw [e1, sub_sub_cancel, P]
    field_simp
  simp only [e] at h
  rw [integral_const_mul] at h
  field_simp at h ⊢
  linarith

lemma g_lim (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {δ : ℝ} (hd : 0 < δ) (y : ℝ)
    (hy : y ∉ Metric.thickening δ (tsupport a)) :
    ∃ L, Tendsto (fun z : ℝ => bq a (y, z) / z) (𝓝[>] 0) (𝓝 L) := by
  have c := (sm1 ha).continuous
  have ic := c.abs.integrable_of_hasCompactSupport hc.deriv.abs (μ := volume)
  have hf (x : ℝ) (h : deriv a x ≠ 0) : δ ≤ |y-x| := by
    by_contra! H
    exact hy (Metric.mem_thickening_iff.mpr
      ⟨x, tsupport_deriv_subset (subset_tsupport _ h), by rwa [Real.dist_eq]⟩)
  let F (z x : ℝ) := -(2/Real.pi) * (deriv a x * ((y-x) * ((z^2+(y-x)^2)^2)⁻¹))
  have key : Tendsto (fun z => ∫ x, F z x) (𝓝[>] 0) (𝓝 (∫ x, F 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2/Real.pi*(δ^3)⁻¹*|deriv a x|)
      (.of_forall fun z => ?_) (.of_forall fun z => .of_forall fun x => ?_) (ic.const_mul _)
      (.of_forall fun x => ?_)
    · exact (measurable_const.mul (c.measurable.mul (by fun_prop))).aestronglyMeasurable
    · by_cases h : deriv a x = 0
      · simp [F, h]
      have d := hf x h
      have q : 0 < |y-x| := hd.trans_le d
      have q2 : 0 < (y-x)^2 := by rw [← sq_abs]; positivity
      have w : |(y-x) * ((z^2+(y-x)^2)^2)⁻¹| ≤ (δ^3)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ ((z^2+(y-x)^2)^2)⁻¹ by positivity), ← div_eq_mul_inv,
          div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc |y-x| * δ^3 ≤ |y-x| * |y-x|^3 := by gcongr
          _ = (|y-x|^2)^2 := by ring
          _ = ((y-x)^2)^2 := by rw [sq_abs]
          _ ≤ _ := by gcongr; linarith [sq_nonneg z]
      have p := Real.pi_pos
      simp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (show 0 < 2/Real.pi by positivity)]
      calc _ ≤ 2/Real.pi*(|deriv a x| * (δ^3)⁻¹) := by gcongr
        _ = _ := by ring
    · by_cases h : deriv a x = 0
      · simp [F, h]
      have q : (y-x) ≠ 0 := abs_pos.1 (hd.trans_le (hf x h))
      have : ContinuousAt (fun z => F z x) 0 := by
        have : ((0:ℝ)^2+(y-x)^2)^2 ≠ 0 := by positivity
        have k : Continuous fun z : ℝ => (z^2+(y-x)^2)^2 := by fun_prop
        exact continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul
          (k.continuousAt.inv₀ this)))
      exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, key.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (bq_eq ha hc (s := (y,z)) hz).symm

lemma linB (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ C in atTop, LinB a δ C := by
  have w (n m : ℕ) : ∀ s ∈ upper, 0 ≤ s.2^n / rho s^m := fun s hs => by
    have := rhoS_pos s; have : 0 < s.2 := hs; positivity
  have w1 (m : ℕ) : ∀ s ∈ upper, 0 ≤ s.2 / rho s^m := fun s hs => by
    have := rhoS_pos s; have : 0 < s.2 := hs; positivity
  have w0 (m : ℕ) : ∀ s ∈ upper, 0 ≤ 1 / rho s^m := fun s hs => by
    have := rhoS_pos s; positivity
  have w' : ∀ s ∈ upper, 0 ≤ 1 / s.2 := fun s hs => one_div_nonneg.2 (le_of_lt hs)
  have one : ∀ s ∈ upper, (0:ℝ) ≤ 1 := fun _ _ => zero_le_one
  filter_upwards [(g_v ha hc).ev one, eventually_all.2 fun i => (g_d ha hc i).ev one,
    (g_dz ha hc).ev (w1 2), eventually_all.2 fun i => eventually_all.2 fun j => (g_dd ha hc i j).ev one,
    (g_b ha hc).ev one, (g_by ha hc).ev one, (g_bz ha hc).ev w', (f_v ha hc hd).ev (w 3 4),
    eventually_all.2 fun i => (f_d ha hc hd i).ev (w 2 3),
    eventually_all.2 fun i => eventually_all.2 fun j => (f_dd ha hc hd i j).ev (w1 2),
    (f_b ha hc hd).ev (w1 3), (f_by ha hc hd).ev (w1 3), (f_bz ha hc hd).ev (w0 2),
    (g_e ha hc).ev (w 2 2), eventually_all.2 fun i => (g_ed ha hc i).ev (w1 2)]
    with C h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  simp only [mul_one, ← mul_div_assoc] at *
  exact {
    smooth := ha
    compact := hc
    v := fun s hs => h1 s hs trivial
    d := fun s hs i => h2 i s hs trivial
    dz := fun s hs => h3 s hs trivial
    dd := fun s hs i j => h4 i j s hs trivial
    b := fun s hs => h5 s hs trivial
    by' := fun s hs => h6 s hs trivial
    bz := fun s hs => h7 s hs trivial
    fv := h8
    fd := fun s hs t i => h9 i s hs t
    fdd := fun s hs t i j => h10 i j s hs t
    fb := h11
    fby := h12
    fbz := h13
    e := fun s hs => h14 s hs trivial
    ed := fun s hs i => h15 i s hs trivial
    lim := g_lim ha hc hd }

variable {g : Fin 4 → ℝ → ℝ}

lemma removed_smooth (hg : Teeth g) (I) : ContDiff ℝ ∞ (removed g I) := by
  unfold removed; exact ContDiff.sum fun i _ => hg.smooth i

lemma sum_supp (g : Fin 4 → ℝ → ℝ) (A : Finset (Fin 4)) :
    tsupport (fun y => ∑ i ∈ A, g i y) ⊆ ⋃ i ∈ A, tsupport (g i) := by
  refine closure_minimal (fun y hy => ?_)
    (A.finite_toSet.isClosed_biUnion fun i _ => isClosed_tsupport _)
  obtain ⟨i,hi,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hy)
  exact mem_biUnion hi (subset_tsupport _ h)

lemma removed_compact (hg : Teeth g) (I) : HasCompactSupport (removed g I) :=
  (Finset.isCompact_biUnion _ fun i _ => hg.compact i).of_isClosed_subset (isClosed_tsupport _)
    (sum_supp g ({0, 1} \ I))

lemma near_sum {A : Finset (Fin 4)} {δ : ℝ} {s : Plane} (h : Near δ (fun y => ∑ i ∈ A, g i y) s) :
    ∃ i ∈ A, s.1 ∈ Metric.thickening δ (tsupport (g i)) := by
  obtain ⟨x,hx,e⟩ := Metric.mem_thickening_iff.mp h.2
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.1 (sum_supp g A hx)
  exact ⟨i,hi,Metric.mem_thickening_iff.mpr ⟨x,hx,e⟩⟩

end LB

open LB in
theorem linBounds : LinBounds := by
  intro g hg
  obtain ⟨δ,hd,sep⟩ := Tilt.separated_scale hg
  have h1 : ∀ᶠ C in atTop, ∀ I, LinB (removed g I) δ C :=
    eventually_all.2 fun I => linB (removed_smooth hg I) (removed_compact hg I) hd
  have h2 : ∀ᶠ C in atTop, ∀ I, LinB (added g I) δ C :=
    eventually_all.2 fun I => linB (added_smooth hg I) (added_compact hg I) hd
  obtain ⟨C,c1,c2,c0⟩ := (h1.and (h2.and (eventually_ge_atTop 0))).exists
  refine ⟨δ,C,hd,c0,c1,c2,fun I J s ⟨n1,n2⟩ => ?_⟩
  obtain ⟨i,hi,p⟩ := near_sum (A := {0, 1} \ I) n1
  obtain ⟨j,hj,q⟩ := near_sum (A := {2, 3} ∩ J) n2
  have ne : i ≠ j := by
    rintro rfl
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi.1 with rfl | rfl <;> simp at hj
  exact disjoint_left.1 (sep ne) p q

end CleanHRT

#print axioms CleanHRT.linBounds
