import CleanSecond.RayB

/-! Piece C, part C: `Ψ` is a `C¹` bijection of the half-plane; the graph `n`; its area. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray
variable {P Q T : Plane → ℝ} {h K : ℝ}

lemma convex_upper : Convex ℝ upper :=
  convex_halfSpace_gt (f := fun s : Plane => s.2) (by constructor <;> simp) 0

lemma Hyp.lip (H : Hyp P Q T h K) {s t : Plane} (hs : s ∈ upper) (ht : t ∈ upper) :
    ‖psi Q T h t - psi Q T h s‖ ≤ 1 / 100 * ‖t - s‖ :=
  convex_upper.norm_image_sub_le_of_norm_fderiv_le (fun _ hx => (H.psi_small hx).1)
    (fun _ hx => (H.psi_small hx).2.2) hs ht

lemma Hyp.inj (H : Hyp P Q T h K) : InjOn (Psi Q T h) upper := by
  intro s hs t ht e
  have l := H.lip hs ht
  have : psi Q T h t - psi Q T h s = -(t - s) := by
    have e' : s + psi Q T h s = t + psi Q T h t := e
    rw [eq_neg_iff_add_eq_zero]
    calc _ = (t + psi Q T h t) - (s + psi Q T h s) := by abel
      _ = 0 := by rw [e', sub_self]
  rw [this, norm_neg] at l
  have : ‖t - s‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

lemma Hyp.surj (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) :
    ∃ s ∈ upper, Psi Q T h s = p := by
  have hz : 0 < p.2 := hp
  set S : Set Plane := {s | p.2 / 2 ≤ s.2 ∧ s.2 ≤ 2 * p.2} with hS
  have hSu : S ⊆ upper := fun s hs => (half_pos hz).trans_le hs.1
  have hc : IsComplete S := ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)).isComplete
  have hm : MapsTo (fun s => p - psi Q T h s) S S := by
    intro s hs
    have h1 : |(psi Q T h s).2| ≤ _ := (norm_snd_le _).trans (H.psi_small (hSu hs)).2.1
    have h2 := abs_le.1 h1
    have h3 : s.2 ≤ 2 * p.2 := hs.2
    constructor
    · change p.2 / 2 ≤ p.2 - (psi Q T h s).2
      linarith [h2.2]
    · change p.2 - (psi Q T h s).2 ≤ 2 * p.2
      linarith [h2.1]
  have hct : ContractingWith (1 / 100) (hm.restrict _ S S) := by
    constructor
    · rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    · refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have := H.lip (hSu a.2) (hSu b.2)
      change ‖(p - psi Q T h a) - (p - psi Q T h b)‖ ≤ _
      rw [show (p - psi Q T h (a : Plane)) - (p - psi Q T h b) = psi Q T h b - psi Q T h a by abel,
        norm_sub_rev (a : Plane) b]
      refine this.trans_eq ?_
      push_cast; ring
  obtain ⟨y, hy, hfy, -⟩ := hct.exists_fixedPoint' (x := p) hc hm
    ⟨by linarith, by linarith⟩ (edist_ne_top _ _)
  refine ⟨y, hSu hy, ?_⟩
  have e : p - psi Q T h y = y := hfy
  unfold Psi
  nth_rw 1 [← e]; abel

/-- The inverse of `Ψ`. -/
def th (Q T : Plane → ℝ) (h : ℝ) : Plane → Plane := Function.invFunOn (Psi Q T h) upper

lemma Hyp.th_mem (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) : th Q T h p ∈ upper :=
  Function.invFunOn_mem (H.surj hp)
lemma Hyp.Psi_th (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) : Psi Q T h (th Q T h p) = p :=
  Function.invFunOn_eq (H.surj hp)
lemma Hyp.th_Psi (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) : th Q T h (Psi Q T h s) = s :=
  H.inj (H.th_mem (H.maps hs)) hs (H.Psi_th (H.maps hs))

lemma Hyp.psi_cd (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) :
    ContDiffAt ℝ 1 (psi Q T h) s :=
  (contDiffAt_const.mul (H.T1 s hs)).smul (gr_cd H.Q2).contDiffAt

lemma Hyp.Psi_cd (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) :
    ContDiffAt ℝ 1 (Psi Q T h) s := contDiffAt_id.add (H.psi_cd hs)

lemma Hyp.Psi_fd (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) :
    HasFDerivAt (Psi Q T h) (ContinuousLinearMap.id ℝ Plane + fderiv ℝ (psi Q T h) s) s :=
  (hasFDerivAt_id s).add (H.psi_small hs).1.hasFDerivAt

lemma Hyp.th_cd (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) : ContDiffAt ℝ 1 (th Q T h) p := by
  have hs := H.th_mem hp
  set s := th Q T h p with hsd
  have hn : ‖-fderiv ℝ (psi Q T h) s‖ < 1 := by
    rw [norm_neg]; exact (H.psi_small hs).2.2.trans_lt (by norm_num)
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofUnit (Units.oneSub _ hn)
  have he : HasFDerivAt (Psi Q T h) (e : Plane →L[ℝ] Plane) s := by
    have : (e : Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane + fderiv ℝ (psi Q T h) s := by
      change (1 - -fderiv ℝ (psi Q T h) s : Plane →L[ℝ] Plane) = _
      rw [sub_neg_eq_add]; rfl
    rw [this]; exact H.Psi_fd hs
  have h1 := (H.Psi_cd hs).to_localInverse he one_ne_zero
  have h2 := ((H.Psi_cd hs).hasStrictFDerivAt he one_ne_zero).localInverse_unique (g := th Q T h)
    (by filter_upwards [isOpen_upper.mem_nhds hs] with x hx using H.th_Psi hx)
  rw [H.Psi_th hp] at h1 h2
  exact h1.congr_of_eventuallyEq h2

lemma Hyp.th_fd (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) : ‖fderiv ℝ (th Q T h) p‖ ≤ 2 := by
  have hs := H.th_mem hp
  have h1 := (H.Psi_fd hs).comp p ((H.th_cd hp).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (Psi Q T h ∘ th Q T h) (ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (by
      filter_upwards [isOpen_upper.mem_nhds hp] with x hx using H.Psi_th hx)
  have e := h1.unique h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have ew : fderiv ℝ (th Q T h) p w = w - fderiv ℝ (psi Q T h) (th Q T h p) (fderiv ℝ (th Q T h) p w) := by
    have : fderiv ℝ (th Q T h) p w + fderiv ℝ (psi Q T h) (th Q T h p) (fderiv ℝ (th Q T h) p w) = w :=
      DFunLike.congr_fun e w
    exact eq_sub_of_add_eq this
  have b : ‖fderiv ℝ (psi Q T h) (th Q T h p) (fderiv ℝ (th Q T h) p w)‖
      ≤ 1 / 100 * ‖fderiv ℝ (th Q T h) p w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact (H.psi_small hs).2.2)
  have c := norm_sub_le w (fderiv ℝ (psi Q T h) (th Q T h p) (fderiv ℝ (th Q T h) p w))
  rw [← ew] at c
  linarith [norm_nonneg w]

/-- The graph. -/
def nn (Q T : Plane → ℝ) (h : ℝ) (p : Plane) : ℝ × ℝ :=
  (uu Q T h (th Q T h p), vv T h (th Q T h p))

lemma Hyp.uu_cd (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) : ContDiffAt ℝ 1 (uu Q T h) s := by
  have hG : ContDiffAt ℝ 1 (gr Q) s := (gr_cd H.Q2).contDiffAt
  have hG1 : ContDiffAt ℝ 1 (fun s => (gr Q s).1) s := hG.fst
  have hG2 : ContDiffAt ℝ 1 (fun s => (gr Q s).2) s := hG.snd
  have hQ : ContDiffAt ℝ 1 Q s := (H.Q2.of_le (by norm_num)).contDiffAt
  have hT := H.T1 s hs
  unfold uu NN
  fun_prop

lemma Hyp.vv_cd (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) : ContDiffAt ℝ 1 (vv T h) s :=
  contDiffAt_const.mul (H.T1 s hs)

lemma Hyp.nn_cd (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) : ContDiffAt ℝ 1 (nn Q T h) p :=
  ((H.uu_cd (H.th_mem hp)).comp p (H.th_cd hp)).prodMk ((H.vv_cd (H.th_mem hp)).comp p (H.th_cd hp))

lemma graphMap_diff {f : Plane → ℝ × ℝ} {s : Plane} (h : DifferentiableAt ℝ f s) :
    DifferentiableAt ℝ (graphMap f) s := by
  have hu : DifferentiableAt ℝ (fun s => (f s).1) s := h.fst
  have hv : DifferentiableAt ℝ (fun s => (f s).2) s := h.snd
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · simpa [graphMap, ofUV, div_eq_inv_mul] using (hu.fun_add hv).const_mul (2⁻¹ : ℝ)
  · simpa [graphMap, ofUV, div_eq_inv_mul] using (hv.fun_sub hu).const_mul (2⁻¹ : ℝ)
  · simp [graphMap, ofUV]
  · simp [graphMap, ofUV]

/-- **Area.** The light-ray surface is a reparametrization of the graph. -/
theorem Hyp.area (H : Hyp P Q T h K) {f lam : Plane → ℝ}
    (hf : ∀ s ∈ upper, nullPoint f (lam s) s
      = ofUV (uu Q T h s) (vv T h s) (Psi Q T h s).1 (Psi Q T h s).2) (ε : ℝ) :
    (nullDeform f lam).area ε = (graphSurface (nn Q T h)).area ε := by
  have hpt : ∀ s ∈ upper, nullPoint f (lam s) s = graphMap (nn Q T h) (Psi Q T h s) := fun s hs => by
    rw [hf s hs, graphMap, nn, H.th_Psi hs]
  have hcΨ : ContinuousOn (Psi Q T h) upper := fun s hs =>
    (H.Psi_cd hs).continuousAt.continuousWithinAt
  have hcφ : ContinuousOn (fun s => graphMap (nn Q T h) (Psi Q T h s)) upper := fun s hs =>
    ((graphMap_diff ((H.nn_cd (H.maps hs)).differentiableAt one_ne_zero)).continuousAt.comp
      (H.Psi_cd hs).continuousAt).continuousWithinAt
  set E : Set Plane := upper ∩ (fun s => graphMap (nn Q T h) (Psi Q T h s)) ⁻¹' cutoffBox ε with hE
  have hEm : MeasurableSet E := by
    obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 hcφ _ (isClosed_cutoffBox ε)
    rw [hE, inter_comm, e]
    exact hu.measurableSet.inter isOpen_upper.measurableSet
  have e0 : (nullDeform f lam).area ε = ∫⁻ s in E, ENNReal.ofReal
      (areaDensity (fun s => nullPoint f (lam s) s) s) := by
    rw [Surface.area, tsum_eq_single 0]
    · simp only [nullDeform, ite_true]
      congr 2
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [mem_preimage, ← hpt s h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [mem_preimage, hpt s h1]; exact h2⟩
    · intro n hn
      simp [nullDeform, hn]
  have hcov : Psi Q T h '' E = upper ∩ graphMap (nn Q T h) ⁻¹' cutoffBox ε := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨H.maps hs.1, hs.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨th Q T h x, ⟨H.th_mem h1, by rw [mem_preimage, H.Psi_th h1]; exact h2⟩, H.Psi_th h1⟩
  rw [e0, area_graph, ← hcov, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hEm
    (fun s hs => (H.Psi_fd hs.1).hasFDerivWithinAt) (H.inj.mono inter_subset_left)]
  refine setLIntegral_congr_fun hEm fun s hs => ?_
  have hev : (fun s => nullPoint f (lam s) s) =ᶠ[𝓝 s] graphMap (nn Q T h) ∘ Psi Q T h := by
    filter_upwards [isOpen_upper.mem_nhds hs.1] with r hr using hpt r hr
  rw [areaDensity_comp hev (H.Psi_fd hs.1)
    (graphMap_diff ((H.nn_cd (H.maps hs.1)).differentiableAt one_ne_zero)),
    ENNReal.ofReal_mul (abs_nonneg _)]

end Ray
end CleanHRT
