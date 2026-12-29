import CleanHRT.Graphs

/-!
# A small tame extremal graph is a candidate, and with part 2 of the hypothesis an HRT surface

So homology, anchoring, embeddedness and spacelikeness of the graphs are proved, not assumed.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

lemma uEdge_continuous {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h τ : ℝ) (I) :
    Continuous (uEdge g h τ I) := by
  have := fun i => (hg.smooth i).continuous
  unfold uEdge removed added
  fun_prop

lemma vEdge_continuous {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h τ : ℝ) (I) :
    Continuous (vEdge g h τ I) := by
  have := fun i => (hg.smooth i).continuous
  unfold vEdge removed added
  fun_prop

lemma edge_bounded {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h τ : ℝ) (I) :
    ∃ B, ∀ y, |uEdge g h τ I y| ≤ B ∧ |vEdge g h τ I y| ≤ B := by
  have r : ∀ y, |removed g I y| ≤ 2 := fun y => by
    rw [rem_eq]
    have a0 := hg.nonneg 0 y; have a1 := hg.nonneg 1 y
    have b0 := hg.le_one 0 y; have b1 := hg.le_one 1 y
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  have a : ∀ y, |added g I y| ≤ 2 := fun y => by
    rw [add_eq]
    have a0 := hg.nonneg 2 y; have a1 := hg.nonneg 3 y
    have b0 := hg.le_one 2 y; have b1 := hg.le_one 3 y
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  refine ⟨|h| * (|τ| * 2 + 2), fun y => ⟨?_, ?_⟩⟩
  · rw [uEdge, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (r y) (abs_nonneg _)) (a y)
  · rw [vEdge, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (a y) (abs_nonneg _)) (r y)

lemma endWeight_le (s : Plane) : endWeight s ≤ s.2 ^ 2 := by
  have h1 : (1 + s.1 ^ 2 + s.2 ^ 2) ^ (-(5 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg s.1, sq_nonneg s.2]) (by norm_num)
  calc endWeight s ≤ s.2 ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := mul_one _

lemma endWeight_le_one (s : Plane) : endWeight s ≤ 1 := by
  have h0 : 1 ≤ 1 + s.1 ^ 2 + s.2 ^ 2 := by nlinarith [sq_nonneg s.1, sq_nonneg s.2]
  have h1 : (1 + s.1 ^ 2 + s.2 ^ 2) ^ (-(5 / 4) : ℝ) ≤ (1 + s.1 ^ 2 + s.2 ^ 2) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  rw [Real.rpow_neg_one] at h1
  calc endWeight s ≤ s.2 ^ 2 * (1 + s.1 ^ 2 + s.2 ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        nlinarith [sq_nonneg s.1]

lemma endWeight_nonneg (s : Plane) : 0 ≤ endWeight s :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)

/-- The graph extended to `z ≤ 0` by its edge values. -/
def closeUp (F : Plane → ℝ) (F₀ : ℝ → ℝ) (s : Plane) : ℝ := if 0 < s.2 then F s else F₀ s.1

lemma closeUp_continuous {F : Plane → ℝ} {F₀ : ℝ → ℝ} (hF : ContinuousOn F upper)
    (h0 : Continuous F₀) {M : ℝ}
    (hb : ∀ s ∈ upper, |F s - F₀ s.1 / (1 + s.2 ^ 2) ^ 2| ≤ M * s.2 ^ 2) :
    Continuous (closeUp F F₀) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s.2 0 with h | h | h
  · have : closeUp F F₀ =ᶠ[𝓝 s] fun s => F₀ s.1 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with x hx
      have hx : x.2 < 0 := hx
      simp [closeUp, not_lt.2 hx.le]
    exact (ContinuousAt.congr (by fun_prop) this.symm)
  · have e : closeUp F F₀ s = F₀ s.1 := by simp [closeUp, h]
    -- compare with `G`, continuous, equal to `F₀` at `z = 0`
    have hG : Continuous fun x : Plane => |F₀ x.1 / (1 + x.2 ^ 2) ^ 2 - F₀ s.1|
        + |M| * x.2 ^ 2 + |F₀ x.1 - F₀ s.1| := by
      have : ∀ x : Plane, (1 + x.2 ^ 2) ^ 2 ≠ 0 := fun x => by positivity
      fun_prop (disch := assumption)
    have hlim : Tendsto (fun x : Plane => |F₀ x.1 / (1 + x.2 ^ 2) ^ 2 - F₀ s.1|
        + |M| * x.2 ^ 2 + |F₀ x.1 - F₀ s.1|) (𝓝 s) (𝓝 0) := by
      have := hG.tendsto s
      simpa [h] using this
    rw [ContinuousAt, e, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) hlim
    rw [Real.dist_eq]
    unfold closeUp
    split_ifs with hx
    · have h1 := hb x hx
      have h2 : M * x.2 ^ 2 ≤ |M| * x.2 ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have h3 := abs_sub_le (F x) (F₀ x.1 / (1 + x.2 ^ 2) ^ 2) (F₀ s.1)
      have h4 := abs_nonneg (F₀ x.1 - F₀ s.1)
      linarith
    · have h1 := abs_nonneg (F₀ x.1 / (1 + x.2 ^ 2) ^ 2 - F₀ s.1)
      have h2 : 0 ≤ |M| * x.2 ^ 2 := by positivity
      linarith
  · have : closeUp F F₀ =ᶠ[𝓝 s] F := by
      filter_upwards [isOpen_upper.mem_nhds h] with x hx
      have hx : 0 < x.2 := hx
      simp [closeUp, hx]
    exact (hF.continuousAt (isOpen_upper.mem_nhds h)).congr this.symm

/-- **Small tame extremal graphs are candidates**: embedded, spacelike, extremal, anchored at the
edge and homologous to the region, at every height and tilt. -/
theorem GoodGraph.isCandidate {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} {I : Finset (Fin 4)}
    {f : Plane → ℝ × ℝ} (hf : GoodGraph g h τ I f) : IsCandidate (edge g h τ I) (graphSurface f) := by
  refine ⟨isSpacelikeSurface_graph hf.smooth hf.slope, hf.extremal, ?_⟩
  obtain ⟨M, hM⟩ := hf.tame
  obtain ⟨B, hB⟩ := edge_bounded hg h τ I
  have hd : ∀ s ∈ upper, DifferentiableAt ℝ f s := fun s hs =>
    (hf.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).differentiableAt (by norm_num)
  have hu0 := uEdge_continuous hg h τ I
  have hv0 := vEdge_continuous hg h τ I
  -- closeness to the edge data, component by component
  have hMs : ∀ s ∈ upper, ‖f s - edgeExt g h τ I s‖ ≤ |M| * endWeight s := fun s hs =>
    (hM s hs).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (endWeight_nonneg _))
  have hcu : ∀ s ∈ upper, |(f s).1 - uEdge g h τ I s.1 / (1 + s.2 ^ 2) ^ 2| ≤ |M| * endWeight s :=
    fun s hs => (norm_fst_le (f s - edgeExt g h τ I s)).trans (hMs s hs)
  have hcv : ∀ s ∈ upper, |(f s).2 - vEdge g h τ I s.1 / (1 + s.2 ^ 2) ^ 2| ≤ |M| * endWeight s :=
    fun s hs => (norm_snd_le (f s - edgeExt g h τ I s)).trans (hMs s hs)
  set U := closeUp (fun s => (f s).1) (uEdge g h τ I) with hU
  set V := closeUp (fun s => (f s).2) (vEdge g h τ I) with hV
  have hfc : ContinuousOn f upper := hf.smooth.continuousOn
  have hw : ∀ s : Plane, |M| * endWeight s ≤ |M| * s.2 ^ 2 := fun s =>
    mul_le_mul_of_nonneg_left (endWeight_le s) (abs_nonneg _)
  have hUc : Continuous U := closeUp_continuous hfc.fst hu0 fun s hs => (hcu s hs).trans (hw s)
  have hVc : Continuous V := closeUp_continuous hfc.snd hv0 fun s hs => (hcv s hs).trans (hw s)
  have bnd : ∀ (F : Plane → ℝ) (F₀ : ℝ → ℝ), (∀ y, |F₀ y| ≤ B) →
      (∀ s ∈ upper, |F s - F₀ s.1 / (1 + s.2 ^ 2) ^ 2| ≤ |M| * endWeight s) →
      ∀ s, |closeUp F F₀ s| ≤ B + |M| := by
    intro F F₀ h1 h2 s
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (h1 0)
    unfold closeUp
    split_ifs with hs
    · have h3 := h2 s hs
      have h4 : |M| * endWeight s ≤ |M| := by
        simpa using mul_le_mul_of_nonneg_left (endWeight_le_one s) (abs_nonneg M)
      have h5 : |F₀ s.1 / (1 + s.2 ^ 2) ^ 2| ≤ B := by
        rw [abs_div, abs_of_pos (show (0:ℝ) < (1 + s.2 ^ 2) ^ 2 by positivity)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by nlinarith [sq_nonneg s.2]))).trans (h1 _)
      have h6 := abs_sub_abs_le_abs_sub (F s) (F₀ s.1 / (1 + s.2 ^ 2) ^ 2)
      linarith
    · linarith [h1 s.1, abs_nonneg M]
  have hUb := bnd _ _ (fun y => (hB y).1) hcu
  have hVb := bnd _ _ (fun y => (hB y).2) hcv
  -- Lipschitz bound for `T = (U + V) / 2` on `z > 0`, then on `z ≥ 0`
  have hconv : Convex ℝ upper := by
    have : upper = (univ : Set ℝ) ×ˢ Ioi (0:ℝ) := by ext s; simp [upper]
    rw [this]; exact convex_univ.prod (convex_Ioi 0)
  have hLip : ∀ s ∈ upper, ∀ s' ∈ upper, ‖f s - f s'‖ ≤ 1 / 10 * ‖s - s'‖ := fun s hs s' hs' =>
    hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hf.slope hs' hs
  have hT1 : ∀ s ∈ upper, ∀ s' ∈ upper,
      |(U s + V s) / 2 - (U s' + V s') / 2| ≤ 1 / 10 * ‖s - s'‖ := by
    intro s hs s' hs'
    have h1 := (norm_fst_le (f s - f s')).trans (hLip s hs s' hs')
    have h2 := (norm_snd_le (f s - f s')).trans (hLip s hs s' hs')
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h1 h2
    have e1 : U s = (f s).1 := by simp only [hU, closeUp]; exact ite_eq_left hs
    have e2 : V s = (f s).2 := by simp only [hV, closeUp]; exact ite_eq_left hs
    have e3 : U s' = (f s').1 := by simp only [hU, closeUp]; exact ite_eq_left hs'
    have e4 : V s' = (f s').2 := by simp only [hV, closeUp]; exact ite_eq_left hs'
    rw [e1, e2, e3, e4, abs_le]
    have h1 := abs_le.1 h1
    have h2 := abs_le.1 h2
    constructor <;> linarith
  have hT2 : ∀ s s' : Plane, 0 ≤ s.2 → 0 ≤ s'.2 →
      |(U s + V s) / 2 - (U s' + V s') / 2| ≤ 1 / 10 * ‖s - s'‖ := by
    intro s s' hs hs'
    have c1 : Tendsto (fun a : ℝ => |(U (s + (0, a)) + V (s + (0, a))) / 2
        - (U (s' + (0, a)) + V (s' + (0, a))) / 2|) (𝓝[>] 0)
        (𝓝 |(U s + V s) / 2 - (U s' + V s') / 2|) := by
      have : Continuous (fun a : ℝ => |(U (s + (0, a)) + V (s + (0, a))) / 2
        - (U (s' + (0, a)) + V (s' + (0, a))) / 2|) := by fun_prop
      have h3 := this.tendsto 0
      have z : ((0:ℝ), (0:ℝ)) = 0 := rfl
      simp only [z, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto c1 ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    have := hT1 (s + (0, a)) (by show 0 < s.2 + a; linarith) (s' + (0, a))
      (by show 0 < s'.2 + a; linarith)
    simpa using this
  refine homologous_graph (edge g h τ I) f (fun s => (V s - U s) / 2) (fun s => (U s + V s) / 2)
    (by fun_prop) (B + |M|) (1 / 10) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro s
    have h1 := abs_le.1 (hUb s)
    have h2 := abs_le.1 (hVb s)
    rw [abs_le]; constructor <;> linarith
  · intro s s' hs hs'
    have h1 := hT2 s s' hs hs'
    have h2 : ‖s - s'‖ ^ 2 ≤ (s.1 - s'.1) ^ 2 + (s.2 - s'.2) ^ 2 := by
      rw [Prod.norm_def]
      rcases max_choice ‖(s - s').1‖ ‖(s - s').2‖ with e | e <;> rw [e] <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sq_abs] <;>
        nlinarith [sq_nonneg (s.1 - s'.1), sq_nonneg (s.2 - s'.2)]
    calc _ = |(U s + V s) / 2 - (U s' + V s') / 2| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / 10 * ‖s - s'‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · intro y; simp [hU, hV, closeUp, edge]
  · intro y; simp [hU, hV, closeUp, edge]
  · intro s hs
    have hs' : 0 < s.2 := hs
    simp only [hU, hV, closeUp, hs', ite_true]
    ext <;> simp <;> ring

/-- The two parts of the hypothesis give an HRT surface for each of the ten regions, and it is a
small tame graph. -/
theorem HRTGraphsExist.exists_hrt {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (H : HRTGraphsExist g) :
    ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ τ₁ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₁, ∀ I ∈ regions,
      ∃ f : Plane → ℝ × ℝ, GoodGraph g h τ I f ∧ IsHRT (edge g h τ I) (graphSurface f) := by
  obtain ⟨⟨h₁, h₁0, H₁⟩, ⟨h₂, h₂0, H₂⟩⟩ := H
  refine ⟨min h₁ h₂, lt_min h₁0 h₂0, fun h hh => ?_⟩
  obtain ⟨τ₁, τ₁0, K₁⟩ := H₁ h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  obtain ⟨τ₂, τ₂0, K₂⟩ := H₂ h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  refine ⟨min τ₁ τ₂, lt_min τ₁0 τ₂0, fun τ hτ I hI => ?_⟩
  obtain ⟨f, hf⟩ := K₁ τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ I hI
  exact ⟨f, hf, hf.isCandidate hg, K₂ τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ I hI f hf⟩

/-- Two HRT surfaces of one edge have the same regulated area in the limit, so the entropy does not
depend on the choice. -/
theorem IsHRT.area_close {E : Edge} {S S' : Surface} (h : IsHRT E S) (h' : IsHRT E S') {η : ℝ}
    (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S.area ε ≤ S'.area ε + ENNReal.ofReal η ∧ S'.area ε ≤ S.area ε + ENNReal.ofReal η :=
  (h.2 S' h'.1 η hη).and (h'.2 S h.1 η hη)

end CleanHRT
