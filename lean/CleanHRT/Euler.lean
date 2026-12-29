import CleanHRT.Variation

/-! First variation in constant null directions, and its strong form on the open half-plane. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def fluxTest (Y Z a : Plane → ℝ) (s : Plane) :=
  Y s * pd 0 a s + Z s * pd 1 a s

def fluxDiv (Y Z : Plane → ℝ) (s : Plane) :=
  pd 0 Y s + pd 1 Z s

lemma off_support_zero {F : Type*} [Zero F] {a : Plane → F} {s : Plane}
    (h : s ∉ tsupport a) : a =ᶠ[𝓝 s] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds h] with t ht
  exact image_eq_zero_of_notMem_tsupport ht

/-- Integration by parts requires no regularity of the coefficient below the edge. -/
theorem flux_parts {Y Z a : Plane → ℝ}
    (hY : ∀ s ∈ upper, ContDiffAt ℝ 1 Y s) (hZ : ∀ s ∈ upper, ContDiffAt ℝ 1 Z s)
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ upper) :
    (∫ s, fluxTest Y Z a s) = -(∫ s, a s * fluxDiv Y Z s) := by
  have reg : ∀ B : Plane → ℝ, (∀ s ∈ upper, ContDiffAt ℝ 1 B s) →
      ContDiff ℝ 1 (fun s => a s * B s) := by
    intro B hB
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases h : s ∈ tsupport a
    · exact ha.contDiffAt.mul (hB s (hs h))
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [off_support_zero h] with t ht
    simp [ht]
  have cp : ∀ B : Plane → ℝ, HasCompactSupport (fun s => a s * B s) := by
    intro B
    refine hc.mono' fun s h => ?_
    by_contra hh
    exact h (by simp [image_eq_zero_of_notMem_tsupport hh])
  have it : ∀ B : Plane → ℝ, (∀ s ∈ upper, ContDiffAt ℝ 1 B s) →
      ∀ i, Integrable (pd i fun s => a s * B s) := fun B hB i =>
    (((reg B hB).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((cp B).fderiv_apply (𝕜 := ℝ) _)
  have ic : Continuous fun s => a s * fluxDiv Y Z s := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases h : s ∈ tsupport a
    · have d : ∀ B : Plane → ℝ, ContDiffAt ℝ 1 B s → ∀ i, ContinuousAt (pd i B) s :=
        fun _ H _ => (H.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      exact ha.continuous.continuousAt.mul
        ((d _ (hY s (hs h)) 0).add (d _ (hZ s (hs h)) 1))
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [off_support_zero h] with t ht
    simp [ht]
  have eq : fluxTest Y Z a = fun s =>
      (pd 0 (fun t => a t * Y t) s + pd 1 (fun t => a t * Z t) s) -
        a s * fluxDiv Y Z s := by
    funext s
    have D : ∀ B : Plane → ℝ, (∀ t ∈ upper, ContDiffAt ℝ 1 B t) → ∀ i,
        pd i (fun t => a t * B t) s = pd i a s * B s + a s * pd i B s := by
      intro B hB i
      by_cases h : s ∈ tsupport a
      · unfold pd
        rw [fderiv_fun_mul (ha.differentiable (by norm_num) s) ((hB s (hs h)).differentiableAt (by norm_num))]
        simp [mul_comm, add_comm]
      have h0 := off_support_zero h
      have h1 : (fun t => a t * B t) =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
        filter_upwards [h0] with t ht
        simp [ht]
      simp [pd, h1.fderiv_eq, h0.fderiv_eq, h0.eq_of_nhds]
    rw [D Y hY, D Z hZ]
    unfold fluxTest fluxDiv
    ring
  have iYZ : Integrable (fun s => pd 0 (fun t => a t * Y t) s + pd 1 (fun t => a t * Z t) s) :=
    (it Y hY 0).add (it Z hZ 1)
  rw [eq]
  dsimp only
  rw [integral_sub iYZ
    (ic.integrable_of_hasCompactSupport (cp _)), integral_add (it Y hY 0) (it Z hZ 1)]
  unfold pd
  rw [integral_fderiv_zero (reg _ hY) (cp _), integral_fderiv_zero (reg _ hZ) (cp _)]
  ring

theorem flux_strong {Y Z : Plane → ℝ}
    (hY : ∀ s ∈ upper, ContDiffAt ℝ 1 Y s) (hZ : ∀ s ∈ upper, ContDiffAt ℝ 1 Z s)
    (hw : ∀ a : Plane → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ upper →
      (∫ s, fluxTest Y Z a s) = 0) :
    ∀ s ∈ upper, fluxDiv Y Z s = 0 := by
  have hd : ContinuousOn (fluxDiv Y Z) upper := by
    intro s hs
    exact (((hY s hs).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const |>.add
      (((hZ s hs).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)).continuousWithinAt
  have ae := isOpen_upper.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hd.locallyIntegrableOn (μ := volume) isOpen_upper.measurableSet) (by
      intro a ha hc hs
      have H := hw a ha hc hs
      rw [flux_parts hY hZ (ha.of_le (by simp)) hc hs, neg_eq_zero] at H
      exact H)
  exact fun s hs => Measure.eqOn_open_of_ae_eq
    (g := fun _ => (0:ℝ)) ((ae_restrict_iff' isOpen_upper.measurableSet).2 ae)
    isOpen_upper hd continuousOn_const hs

/-- Columns of the graph derivative. -/
def col (f : Plane → Plane) (i : Fin 2) (s : Plane) := fderiv ℝ f s (pbasis i)

def rad (p q : Plane) : ℝ :=
  1 - (p.1*p.2 + q.1*q.2) - (p.1*q.2 - q.1*p.2)^2/4

/-- The derivative of the area density in a fixed field direction d, for the first
column. Exchanging the columns gives the derivative for the second column. -/
def current (d p q : Plane) (z : ℝ) : ℝ :=
  (-(d.1*p.2 + d.2*p.1) - (p.1*q.2 - q.1*p.2)*(d.1*q.2 - q.1*d.2)/2)
    / (2 * √(rad p q)) / z^2

def Jy (d : Plane) (f : Plane → Plane) (s : Plane) := current d (col f 0 s) (col f 1 s) s.2
def Jz (d : Plane) (f : Plane → Plane) (s : Plane) := current d (col f 1 s) (col f 0 s) s.2

lemma rad_swap (p q : Plane) : rad q p = rad p q := by unfold rad; ring

lemma rad_eq (p q : Plane) (v : Fin 2 → Bulk) :
    dN ![ofUV p.1 p.2 1 0, ofUV q.1 q.2 0 1] v 0 = rad p q := by
  simp [dN, mE, mink_ofUV, rad]
  ring

lemma current_eq (d p q : Plane) (u v z : ℝ) :
    dA' ![ofUV p.1 p.2 1 0, ofUV q.1 q.2 0 1]
      ![ofUV (d.1*u) (d.2*u) 0 0, ofUV (d.1*v) (d.2*v) 0 0] z 0 0 =
      current d p q z * u + current d q p z * v := by
  simp only [dA', rad_eq, current, rad_swap p q]
  simp [dN', mE', mE, mink_ofUV]
  ring

variable {g : Fin 4 → ℝ → ℝ} {h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane}

lemma GoodGraph.rad_pos (hf : GoodGraph g h τ I f) (s : Plane) (hs : s ∈ upper) :
    0 < rad (col f 0 s) (col f 1 s) := by
  have ht := ((isSpacelikeSurface_graph hf.smooth hf.slope).spacelike 0 s
    (by simpa [graphSurface] using hs)).2
  have hd := (hf.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).differentiableAt (by norm_num)
  simp only [graphSurface, gram_graph hd] at ht
  have hz : 0 < s.2 := hs
  convert mul_pos ht (pow_pos hz 4) using 1
  simp only [rad, col, pbasis, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

lemma GoodGraph.currents (hf : GoodGraph g h τ I f) (d : Plane) :
    (∀ s ∈ upper, ContDiffAt ℝ 1 (Jy d f) s) ∧ (∀ s ∈ upper, ContDiffAt ℝ 1 (Jz d f) s) := by
  have H : ∀ i j : Fin 2, ∀ s ∈ upper, 0 < rad (col f i s) (col f j s) →
      ContDiffAt ℝ 1 (fun t => current d (col f i t) (col f j t) t.2) s := by
    intro i j s hs hr
    have cc : ∀ i, ContDiffAt ℝ 1 (col f i) s := fun _ =>
      ((hf.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const
    have hi := cc i
    have hj := cc j
    have cr : ContDiffAt ℝ 1 (fun t => rad (col f i t) (col f j t)) s := by
      unfold rad
      fun_prop
    have cn : 2 * √(rad (col f i s) (col f j s)) ≠ 0 := by positivity
    have hz : 0 < s.2 := hs
    refine ContDiffAt.div (ContDiffAt.div ?_ (contDiffAt_const.mul (cr.sqrt hr.ne')) cn)
      (contDiffAt_snd.pow 2) (by positivity)
    fun_prop
  exact ⟨fun s hs => H 0 1 s hs (hf.rad_pos s hs),
    fun s hs => H 1 0 s hs (by rw [rad_swap]; exact hf.rad_pos s hs)⟩

set_option maxHeartbeats 1200000 in
theorem GoodGraph.weak (hf : GoodGraph g h τ I f) (d : Plane) (a : Plane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ upper) :
    (∫ s, fluxTest (Jy d f) (Jz d f) a s) = 0 := by
  let φ := (graphSurface f).φ 0
  let ψ : Plane → Bulk := fun s => ofUV (d.1 * a s) (d.2 * a s) 0 0
  have cψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [ψ, ofUV] <;> fun_prop
  have sub : tsupport ψ ⊆ tsupport a := by
    apply closure_minimal _ (isClosed_tsupport a)
    intro s h
    by_contra H
    apply h
    ext i
    fin_cases i <;> simp [ψ, ofUV, image_eq_zero_of_notMem_tsupport H]
  have cpt : HasCompactSupport ψ := IsCompact.of_isClosed_subset hc (isClosed_tsupport ψ) sub
  have dφ (s) (hsu : s ∈ upper) :
      (fun i => fderiv ℝ φ s (pbasis i)) =
        ![ofUV (col f 0 s).1 (col f 0 s).2 1 0, ofUV (col f 1 s).1 (col f 1 s).2 0 1] := by
    have hd := (hf.smooth.contDiffAt (isOpen_upper.mem_nhds hsu)).differentiableAt (by norm_num)
    funext i
    fin_cases i <;> exact ofUV_hasFDerivAt hd _
  have dψ (s) : (fun i => fderiv ℝ ψ s (pbasis i)) =
        ![ofUV (d.1*pd 0 a s) (d.2*pd 0 a s) 0 0, ofUV (d.1*pd 1 a s) (d.2*pd 1 a s) 0 0] := by
    have D := (ha.differentiable (by simp) s).hasFDerivAt
    have e := ofUV_hasFDerivAt4 (D.const_mul d.1).differentiableAt (D.const_mul d.2).differentiableAt
      (differentiableAt_const (0:ℝ)) (differentiableAt_const (0:ℝ))
    funext i
    fin_cases i <;> simp [ψ, e, (D.const_mul d.1).fderiv, (D.const_mul d.2).fderiv, pd]
  have cφ : ContDiffOn ℝ 2 φ upper := by
    simpa [graphSurface, φ] using (isSpacelikeSurface_graph hf.smooth hf.slope).smooth 0
  have key := hasDerivAt_area (φ := φ) (ψ := ψ) isOpen_upper cφ (fun _ hh => hh)
    (fun s hh => by rw [dφ s hh, rad_eq]; exact hf.rad_pos s hh) cψ cpt (sub.trans hs)
  refine Eq.trans ?_ (key.unique (hf.extremal 0 ψ cψ cpt (by
    simpa [graphSurface] using sub.trans hs)))
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hu : s ∈ upper
  · dsimp only
    rw [dφ s hu, dψ, show φ s 3 = s.2 from rfl, show ψ s 3 = 0 from rfl, current_eq]
    rfl
  have ha0 := off_support_zero (mt (@hs s) hu)
  have hψ0 := off_support_zero (a := ψ) (s := s) (fun H => hu (hs (sub H)))
  simp [fluxTest, pd, ha0.fderiv_eq, hψ0.fderiv_eq, hψ0.eq_of_nhds, dA', dN', mE', mink]

/-- The two pointwise Euler–Lagrange equations, paired with an arbitrary constant direction. -/
theorem GoodGraph.euler (hf : GoodGraph g h τ I f) (d : Plane) :
    ∀ s ∈ upper, fluxDiv (Jy d f) (Jz d f) s = 0 :=
  flux_strong (hf.currents d).1 (hf.currents d).2 (hf.weak d)

/-- Test with C¹ data, for instance a cutoff times a component of the error. -/
theorem GoodGraph.test (hf : GoodGraph g h τ I f) (d : Plane) (a : Plane → ℝ)
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ upper) :
    (∫ s, fluxTest (Jy d f) (Jz d f) a s) = 0 := by
  rw [flux_parts (hf.currents d).1 (hf.currents d).2 ha hc hs]
  have H : ∀ s, a s * fluxDiv (Jy d f) (Jz d f) s = 0 := by
    intro s
    by_cases h : s ∈ tsupport a
    · rw [hf.euler d s (hs h), mul_zero]
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  simp [H]
end CleanHRT
