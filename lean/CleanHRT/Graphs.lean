import CleanHRT.Slice
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
/-- Any graph (x,t) = (X,T)(y,z) with X continuous, T bounded and K-Lipschitz with K<1 up to z=0, and with the
edge as trace, is homologous in the sense of `IsHomologous`. No use of tilt: τ = 0 is allowed. -/
theorem homologous_graph (E : Edge) (f : Plane → ℝ × ℝ) (X T : ℝ × ℝ → ℝ) (hX : Continuous X)
    (B K : ℝ) (hK0 : 0 ≤ K) (hK : K < 1) (hB : ∀ s, |T s| ≤ B)
    (hT : ∀ s s' : ℝ × ℝ, 0 ≤ s.2 → 0 ≤ s'.2 → (T s - T s') ^ 2 ≤ K ^ 2 * ((s.1 - s'.1) ^ 2 + (s.2 - s'.2) ^ 2))
    (hX0 : ∀ y, X (y, 0) = E.X y) (hT0 : ∀ y, T (y, 0) = E.T y)
    (hf : ∀ s ∈ upper, f s = (T s - X s, T s + X s)) :
    IsHomologous E (graphSurface f) := by
  have hK2 : K ^ 2 < 1 := by nlinarith
  have hcX : Continuous fun p : Space => X (p 1, p 2) := by fun_prop
  refine ⟨fun p => T (p 1, p 2), ⟨?_, ?_⟩, fun y => by simpa [pt] using hT0 y,
    {p | p 0 < X (p 1, p 2)} ∩ {p | 0 ≤ p 2}, ⟨_, isOpen_lt (by fun_prop) hcX, rfl⟩, ?_, ?_, ?_⟩
  · intro p q hp hq hne
    have h1 := hT (p 1, p 2) (q 1, q 2) hp hq
    simp only at h1 ⊢
    by_cases h0 : p 0 = q 0
    · have : 0 < (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
        by_contra hc
        have e1 : p 1 = q 1 := by nlinarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
        have e2 : p 2 = q 2 := by nlinarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
        exact hne (by ext i; fin_cases i <;> assumption)
      nlinarith [sq_nonneg (p 0 - q 0)]
    · have : 0 < (p 0 - q 0) ^ 2 := by have := sub_ne_zero.2 h0; positivity
      nlinarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
  · have h1 : Tendsto (fun p : Space => ‖p‖ - B) (cocompact Space ⊓ 𝓟 {p | 0 ≤ p 2}) atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_norm_cocompact_atTop).mono_left inf_le_left)
    refine tendsto_atTop_mono (fun p => ?_) h1
    have h2 : ‖p‖ ≤ √((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [Real.norm_eq_abs, sq_abs]
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have := hB (p 1, p 2)
    linarith
  · intro x y; simp [pt, hX0]
  all_goals
    have hcl : closure ({p : Space | p 0 < X (p 1, p 2)} ∩ {p | 0 ≤ p 2}) = {p | p 0 ≤ X (p 1, p 2)} ∩ {p | 0 ≤ p 2} := by
      apply Subset.antisymm
      · refine closure_minimal ?_ ((isClosed_le (by fun_prop) hcX).inter (isClosed_le continuous_const (by fun_prop)))
        exact inter_subset_inter_left _ fun p (hp : p 0 < X (p 1, p 2)) => (show p 0 ≤ X (p 1, p 2) from hp.le)
      · rintro p ⟨h1, h2⟩
        have ht : Tendsto (fun n : ℝ => (![p 0 - n, p 1, p 2] : Space)) (𝓝[>] 0) (𝓝 p) := by
          have : Continuous (fun n : ℝ => (![p 0 - n, p 1, p 2] : Space)) := by
            refine continuous_pi fun i => ?_
            fin_cases i <;> simp <;> fun_prop
          have h3 := this.tendsto 0
          have e : (![p 0 - 0, p 1, p 2] : Space) = p := by ext i; fin_cases i <;> simp
          rw [e] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto ht ?_
        filter_upwards [self_mem_nhdsWithin] with n hn
        have hn : 0 < n := hn
        have h1 : p 0 ≤ X (p 1, p 2) := h1
        exact ⟨by simp only [mem_ofPred_eq]; simp; linarith, by simpa using h2⟩
  · intro x y; rw [hcl]; simp [pt, hX0]
  · rw [hcl]
    ext p
    simp only [Surface.carrier, graphSurface, mem_iUnion, mem_image]
    constructor
    · rintro ⟨n, s, hs, rfl⟩
      by_cases hn : n = 0
      · simp only [hn, ite_true] at hs
        rw [hf s hs]
        have hs' : 0 < s.2 := hs
        refine ⟨by simpa [ofUV] using hs', ?_, ?_⟩
        · simp [ofUV, pt, hs'.le]
        · simp [ofUV, pt]
      · simp [hn] at hs
    · rintro ⟨h0, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨0, (p 2, p 3), by simpa [upper] using h0, ?_⟩
      rw [hf _ (by simpa [upper] using h0)]
      have e1 : p 1 = X (p 2, p 3) := by
        have a : p 1 ≤ X (p 2, p 3) := by simpa [pt] using h1
        refine le_antisymm a (not_lt.1 fun hc => h3 ⟨by simpa [pt] using hc, by simpa [pt] using h0.le⟩)
      have e0 : p 0 = T (p 2, p 3) := by simpa [pt] using h4
      ext i; fin_cases i <;> simp [ofUV, e1, e0]

/-! ### Induced metric and area element of a graph -/

lemma ofUV_hasFDerivAt {f : Plane → ℝ × ℝ} {s : Plane} (hf : DifferentiableAt ℝ f s) (w : Plane) :
    fderiv ℝ (fun s => ofUV (f s).1 (f s).2 s.1 s.2) s w
      = ofUV (fderiv ℝ f s w).1 (fderiv ℝ f s w).2 w.1 w.2 := by
  have h1 : HasFDerivAt f (fderiv ℝ f s) s := hf.hasFDerivAt
  have hu := h1.fst
  have hv := h1.snd
  have hy : HasFDerivAt (fun s : Plane => s.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) s := hasFDerivAt_fst
  have hz : HasFDerivAt (fun s : Plane => s.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) s := hasFDerivAt_snd
  have key : HasFDerivAt (fun s => ofUV (f s).1 (f s).2 s.1 s.2)
      (ContinuousLinearMap.pi ![(1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f s)
          + (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ f s)),
        (1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ f s)
          - (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f s)),
        ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]) s := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine ((hu.add hv).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun x => ?_) |>.congr_fderiv ?_
      · simp [ofUV]; ring
      · ext <;> simp
    · refine ((hv.sub hu).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun x => ?_) |>.congr_fderiv ?_
      · simp [ofUV]; ring
      · ext <;> simp
    · exact hy
    · exact hz
  rw [key.fderiv]
  ext i
  fin_cases i <;> simp [ofUV] <;> ring

lemma mink_ofUV (u v y z u' v' y' z' : ℝ) :
    mink (ofUV u v y z) (ofUV u' v' y' z') = -(u * v' + v * u') / 2 + y * y' + z * z' := by
  simp [mink, ofUV]; ring

lemma gram_graph {f : Plane → ℝ × ℝ} {s : Plane} (hf : DifferentiableAt ℝ f s) (i j : Fin 2) :
    gram (fun s => ofUV (f s).1 (f s).2 s.1 s.2) s i j
      = (-((fderiv ℝ f s (pbasis i)).1 * (fderiv ℝ f s (pbasis j)).2
          + (fderiv ℝ f s (pbasis i)).2 * (fderiv ℝ f s (pbasis j)).1) / 2
          + (pbasis i).1 * (pbasis j).1 + (pbasis i).2 * (pbasis j).2) / s.2 ^ 2 := by
  rw [gram, ofUV_hasFDerivAt hf, ofUV_hasFDerivAt hf, adsInner, mink_ofUV]
  simp [ofUV]

/-- **Area element of a graph**: `z⁻² √(1 - ∇u·∇v - (∇u × ∇v)²/4)`. -/
theorem areaDensity_graph {f : Plane → ℝ × ℝ} {s : Plane} (hf : DifferentiableAt ℝ f s)
    (hs : 0 < s.2) :
    areaDensity (fun s => ofUV (f s).1 (f s).2 s.1 s.2) s =
      √(1 - ((fderiv ℝ f s (1, 0)).1 * (fderiv ℝ f s (1, 0)).2
            + (fderiv ℝ f s (0, 1)).1 * (fderiv ℝ f s (0, 1)).2)
          - ((fderiv ℝ f s (1, 0)).1 * (fderiv ℝ f s (0, 1)).2
            - (fderiv ℝ f s (0, 1)).1 * (fderiv ℝ f s (1, 0)).2) ^ 2 / 4) / s.2 ^ 2 := by
  rw [areaDensity, gram_graph hf, gram_graph hf, gram_graph hf]
  have h2 : (0:ℝ) < s.2 ^ 2 := by positivity
  have e : ∀ A : ℝ, √A / s.2 ^ 2 = √(A / (s.2 ^ 2) ^ 2) := fun A => by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq h2.le]
  rw [e]
  congr 1
  simp only [pbasis, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- On the null plane `v = 0` every graph has the area element `z⁻²` of the straight surface. -/
theorem areaDensity_null {f : Plane → ℝ} {s : Plane} (hf : DifferentiableAt ℝ f s) (hs : 0 < s.2) :
    areaDensity (fun s => ofUV (f s) 0 s.1 s.2) s = 1 / s.2 ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun s => (f s, (0:ℝ))) s := hf.prodMk (differentiableAt_const _)
  have h2 := areaDensity_graph h1 hs
  have h3 : ∀ w, (fderiv ℝ (fun s => (f s, (0:ℝ))) s w).2 = 0 := fun w => by
    rw [(hf.hasFDerivAt.prodMk (hasFDerivAt_const (0:ℝ) s)).fderiv]; simp
  simpa [h3] using h2

/-! ### A small `C²` graph is an embedded spacelike surface -/

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_snd

theorem isSpacelikeSurface_graph {f : Plane → ℝ × ℝ} (hf : ContDiffOn ℝ 2 f upper)
    (hslope : ∀ s ∈ upper, ‖fderiv ℝ f s‖ ≤ 1 / 10) : IsSpacelikeSurface (graphSurface f) := by
  have hd : ∀ s ∈ upper, DifferentiableAt ℝ f s := fun s hs =>
    (hf.contDiffAt (isOpen_upper.mem_nhds hs)).differentiableAt (by norm_num)
  have hD : ∀ n, (graphSurface f).D n ⊆ upper := fun n => by
    simp only [graphSurface]; split_ifs <;> simp
  have hcar : (graphSurface f).carrier
      = (fun s => ofUV (f s).1 (f s).2 s.1 s.2) '' upper := by
    ext p
    simp only [Surface.carrier, graphSurface, mem_iUnion, mem_image]
    constructor
    · rintro ⟨n, s, hs, rfl⟩
      exact ⟨s, hD n hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨0, s, by simpa using hs, rfl⟩
  have hinj : Function.Injective (fun s : Plane => ofUV (f s).1 (f s).2 s.1 s.2) := fun a b hab => by
    have h2 := congrFun hab 2
    have h3 := congrFun hab 3
    simp only [ofUV] at h2 h3
    exact Prod.ext (by simpa using h2) (by simpa using h3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n => Subset.rfl, rfl, ?_⟩
  · intro n; simp only [graphSurface]; split_ifs <;> simp [isOpen_upper]
  · intro n
    refine ContDiffOn.mono ?_ (hD n)
    simp only [graphSurface]
    rw [contDiffOn_pi]
    intro i
    have h1 : ContDiffOn ℝ 2 (fun s => (f s).1) upper := hf.fst
    have h2 : ContDiffOn ℝ 2 (fun s => (f s).2) upper := hf.snd
    fin_cases i
    · simpa [ofUV] using (h1.add h2).div_const 2
    · simpa [ofUV] using (h2.sub h1).div_const 2
    · simpa [ofUV] using contDiff_fst.contDiffOn
    · simpa [ofUV] using contDiff_snd.contDiffOn
  · intro n s hs
    have hs' : 0 < s.2 := hD n hs
    simpa [graphSurface, ofUV] using hs'
  · intro n s hs
    have hs' : 0 < s.2 := hD n hs
    have hfd := hd s (hD n hs)
    have b : ∀ w : Plane, ‖w‖ ≤ 1 → |(fderiv ℝ f s w).1| ≤ 1 / 10 ∧ |(fderiv ℝ f s w).2| ≤ 1 / 10 := by
      intro w hw
      have h1 : ‖fderiv ℝ f s w‖ ≤ 1 / 10 := by
        calc _ ≤ ‖fderiv ℝ f s‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 / 10 * 1 := mul_le_mul (hslope s (hD n hs)) hw (norm_nonneg _) (by norm_num)
          _ = _ := by norm_num
      exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
    obtain ⟨a1, a2⟩ := b (1, 0) (by simp [Prod.norm_def])
    obtain ⟨a3, a4⟩ := b (0, 1) (by simp [Prod.norm_def])
    simp only [graphSurface]
    rw [gram_graph hfd, gram_graph hfd, gram_graph hfd]
    simp only [pbasis, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize (fderiv ℝ f s (1, 0)).1 = p1 at *
    generalize (fderiv ℝ f s (1, 0)).2 = q1 at *
    generalize (fderiv ℝ f s (0, 1)).1 = p2 at *
    generalize (fderiv ℝ f s (0, 1)).2 = q2 at *
    have m : ∀ x y : ℝ, |x| ≤ 1 / 10 → |y| ≤ 1 / 10 → |x * y| ≤ 1 / 100 := fun x y hx hy => by
      rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
    have c1 := abs_le.1 (m _ _ a1 a2)
    have c2 := abs_le.1 (m _ _ a3 a4)
    have c3 := abs_le.1 (m _ _ a1 a4)
    have c4 := abs_le.1 (m _ _ a3 a2)
    have hz : 0 < s.2 ^ 2 := by positivity
    constructor
    · apply div_pos _ hz; nlinarith
    · have : ∀ A B C : ℝ, A / s.2 ^ 2 * (B / s.2 ^ 2) - (C / s.2 ^ 2) ^ 2
          = (A * B - C ^ 2) / (s.2 ^ 2) ^ 2 := fun A B C => by field_simp
      rw [this]
      apply div_pos _ (by positivity)
      nlinarith
  · intro n; exact hinj.injOn
  · intro n O hO hOo
    refine ⟨{p | (p 2, p 3) ∈ O}, hOo.preimage (by fun_prop), ?_⟩
    rw [hcar]
    ext p
    simp only [mem_image, mem_inter_iff, graphSurface]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by simpa [ofUV] using hs, s, hD n (hO hs), rfl⟩
    · rintro ⟨h1, s, hs, rfl⟩
      exact ⟨s, by simpa [ofUV] using h1, rfl⟩
  · intro n; simp only [graphSurface]; split_ifs <;> simp [isOpen_upper.measurableSet]
  · intro m n hmn
    simp only [graphSurface]
    by_cases hm : m = 0
    · have hn : n ≠ 0 := fun h => hmn (hm.trans h.symm)
      simp [hn]
    · simp [hm]

end CleanHRT
