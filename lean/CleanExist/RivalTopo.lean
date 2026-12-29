import CleanExist.RivalPoint
import CleanHRT.Candidate

/-!
# Rivals, part 5: the surface with its edge is closed, and `N → ∞` on it
-/

open Filter Topology Set

noncomputable section
namespace CleanHRT.Rival

/-- The data of `IsHomologous`, unbundled. -/
structure Side (E : Edge) (σ : Space → ℝ) (R O : Set Space) : Prop where
  slice : IsAcausalSlice σ
  edge : ∀ y, σ (pt (E.X y) y 0) = E.T y
  isOpen : IsOpen O
  eq : R = O ∩ {p | 0 ≤ p 2}
  tr : ∀ x y, pt x y 0 ∈ R ↔ x < E.X y
  trc : ∀ x y, pt x y 0 ∈ closure R ↔ x ≤ E.X y

/-- Spatial part. -/
def sp (p : Bulk) : Space := pt (p 1) (p 2) (p 3)

lemma continuous_pt : Continuous fun q : ℝ × ℝ × ℝ => pt q.1 q.2.1 q.2.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [pt] <;> fun_prop

lemma continuous_sp : Continuous sp :=
  continuous_pt.comp (f := fun p : Bulk => (p 1, p 2, p 3)) (by fun_prop)

/-- The surface together with its edge. -/
def cl (σ : Space → ℝ) (R : Set Space) : Set Bulk :=
  {p | 0 ≤ p 3 ∧ sp p ∈ closure R \ R ∧ p 0 = σ (sp p)}

variable {E : Edge} {σ : Space → ℝ} {R O : Set Space}

/-- Euclidean length. -/
def len (q : Space) : ℝ := √((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)

lemma norm_le_len (q : Space) : ‖q‖ ≤ len q := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp <;> linarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]

lemma len_le (q : Space) : len q ≤ 2 * ‖q‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, (q i) ^ 2 ≤ ‖q‖ ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm q i) 2
  linarith [h 0, h 1, h 2, sq_nonneg ‖q‖]

lemma IsAcausalSlice.abs_sub_le (h : IsAcausalSlice σ) {p q : Space} (hp : 0 ≤ p 2)
    (hq : 0 ≤ q 2) : |σ p - σ q| ≤ len (p - q) := by
  by_cases e : p = q
  · subst e; simp [len]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]; exact (h.acausal p q hp hq e).le

lemma IsAcausalSlice.continuousOn (h : IsAcausalSlice σ) :
    ContinuousOn σ {p | 0 ≤ p 2} := by
  have : LipschitzOnWith 2 σ {p | 0 ≤ p 2} := LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
    rw [Real.dist_eq, dist_eq_norm]
    exact (IsAcausalSlice.abs_sub_le h hp hq).trans (len_le _)
  exact this.continuousOn

lemma Side.isClosed (h : Side E σ R O) : IsClosed (cl σ R) := by
  have h0 : IsClosed {p : Bulk | 0 ≤ p 3} := isClosed_le continuous_const (by fun_prop)
  have hc : ContinuousOn (fun p : Bulk => p 0 - σ (sp p)) {p : Bulk | 0 ≤ p 3} := by
    refine (by fun_prop : Continuous fun p : Bulk => p 0).continuousOn.sub ?_
    exact (IsAcausalSlice.continuousOn h.slice).comp continuous_sp.continuousOn
      fun p hp => by simpa [sp, pt] using hp
  have h1 := hc.preimage_isClosed_of_isClosed h0 (isClosed_singleton (x := (0:ℝ)))
  have h2 : IsClosed (sp ⁻¹' (closure R ∩ Oᶜ)) :=
    (isClosed_closure.inter h.isOpen.isClosed_compl).preimage continuous_sp
  convert h1.inter h2 using 1
  ext p
  simp only [cl, mem_ofPred_eq, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_singleton_iff, h.eq,
    mem_compl_iff, sub_eq_zero]
  have : (sp p) 2 = p 3 := by simp [sp, pt]
  rw [this]; tauto

lemma tendsto_sp (h : IsAcausalSlice σ) :
    Tendsto sp (cocompact Bulk ⊓ 𝓟 (cl σ R)) (cocompact Space ⊓ 𝓟 {p | 0 ≤ p 2}) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · rw [← Metric.cobounded_eq_cocompact (α := Space), ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun p : Bulk => (‖p‖ - |σ 0|) / 2) (cocompact Bulk ⊓ 𝓟 (cl σ R)) atTop :=
      ((tendsto_atTop_add_const_right _ (-|σ 0|)
        (tendsto_norm_cocompact_atTop.mono_left inf_le_left)).atTop_div_const (by norm_num))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
    have h2 : |p 0| ≤ |σ 0| + 2 * ‖sp p‖ := by
      have := IsAcausalSlice.abs_sub_le h (p := sp p) (q := 0) (by simpa [sp, pt] using hp.1) (by simp)
      rw [sub_zero, ← hp.2.2] at this
      have h3 := abs_sub_abs_le_abs_sub (p 0) (σ 0)
      linarith [len_le (sp p)]
    have h3 : ‖p‖ ≤ |σ 0| + 2 * ‖sp p‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have hn := norm_nonneg (sp p); have ha := abs_nonneg (σ 0)
      have k0 := norm_le_pi_norm (sp p) 0
      have k1 := norm_le_pi_norm (sp p) 1
      have k2 := norm_le_pi_norm (sp p) 2
      simp only [sp, pt] at k0 k1 k2
      simp at k0 k1 k2
      fin_cases i <;> simp only [Real.norm_eq_abs] <;> simp
      · exact h2
      all_goals simp only [sp, pt] at *; linarith
    linarith
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
    simpa [sp, pt] using hp.1

/-- `ε N` beats `|t| + |x|` far out on the surface. -/
lemma Side.coercive (h : Side E σ R O) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ p in cocompact Bulk ⊓ 𝓟 (cl σ R), B + |p 0| + |p 1| ≤ ε * NN p := by
  have h1 := (h.slice.closes.comp (tendsto_sp (R := R) h.slice)).eventually_ge_atTop (3 / ε)
  have h2 := ((tendsto_norm_cocompact_atTop.mono_left inf_le_left).comp
    (tendsto_sp (R := R) h.slice)).eventually_ge_atTop (|B|)
  filter_upwards [h1, h2, mem_inf_of_right (mem_principal_self _)] with p h3 h4 hp
  have h5 : ‖sp p‖ ≤ len (sp p) := norm_le_len _
  have h3 : 3 / ε ≤ len (sp p) - |σ (sp p)| := h3
  have h4 : |B| ≤ ‖sp p‖ := h4
  rw [← hp.2.2] at h3
  have h6 : NN p = 1 + (len (sp p) - |p 0|) * (len (sp p) + |p 0|) := by
    have e1 : len (sp p) ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
      rw [len, Real.sq_sqrt (by positivity)]; simp [sp, pt]
    have e2 := sq_abs (p 0)
    simp only [NN, mink]; linear_combination e2 - e1
  have h7 : |p 1| ≤ len (sp p) := by
    refine (norm_le_pi_norm (sp p) 0).trans h5
  have h0 : 0 ≤ len (sp p) := Real.sqrt_nonneg _
  have h8 : 3 / ε * len (sp p) ≤ (len (sp p) - |p 0|) * (len (sp p) + |p 0|) := by
    have := abs_nonneg (p 0)
    have h12 : 0 < 3 / ε := by positivity
    exact mul_le_mul h3 (by linarith) h0 (h12.le.trans h3)
  have h9 : ε * (3 / ε * len (sp p)) = 3 * len (sp p) := by field_simp
  have h10 := mul_le_mul_of_nonneg_left h8 hε.le
  have h11 : 0 < 3 / ε := by positivity
  rw [h6, mul_add]
  linarith [le_abs_self B]

/-- Maxima exist, and lie on the surface when the edge values are lower. -/
lemma Side.exists_max (h : Side E σ R O) {H : Bulk → ℝ} (hc : Continuous H) {p : Bulk}
    (hp : p ∈ cl σ R) (hev : ∀ᶠ q in cocompact Bulk ⊓ 𝓟 (cl σ R), H q ≤ H p)
    (hedge : ∀ q ∈ cl σ R, q 3 = 0 → H q < H p) :
    ∃ q ∈ cl σ R, 0 < q 3 ∧ H p ≤ H q ∧ IsMaxOn H {q | q ∈ cl σ R ∧ 0 < q 3} q := by
  obtain ⟨q, hq, hm⟩ := hc.continuousOn.exists_isMaxOn' h.isClosed hp hev
  refine ⟨q, hq, lt_of_le_of_ne hq.1 fun e => ?_, hm hp, hm.of_subset fun x hx => hx.1⟩
  exact absurd (hm hp) (not_le.2 (hedge q hq e.symm))

/-- On the edge the surface has the prescribed values. -/
lemma Side.on_edge (h : Side E σ R O) {q : Bulk} (hq : q ∈ cl σ R) (h0 : q 3 = 0) :
    q 0 = E.T (q 2) ∧ q 1 = E.X (q 2) := by
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hq
  rw [sp, h0] at h1 h2 h3
  rw [h.trc] at h1; rw [h.tr] at h2
  have e : q 1 = E.X (q 2) := le_antisymm h1 (not_lt.1 h2)
  rw [e, h.edge] at h3
  exact ⟨h3, e⟩

/-- `closeUp` is continuous when the edge value is approached linearly. -/
lemma closeUp_cont {F : Plane → ℝ} {F₀ : ℝ → ℝ} (hF : ContinuousOn F upper)
    (h0 : Continuous F₀) {M : ℝ} (hb : ∀ s ∈ upper, |F s - F₀ s.1| ≤ M * s.2) :
    Continuous (closeUp F F₀) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases h : 0 < s.2
  · have : closeUp F F₀ =ᶠ[𝓝 s] F := by
      filter_upwards [isOpen_upper.mem_nhds h] with x hx
      have hx : 0 < x.2 := hx
      simp [closeUp, hx]
    exact (hF.continuousAt (isOpen_upper.mem_nhds h)).congr this.symm
  · have e : closeUp F F₀ s = F₀ s.1 := by simp [closeUp, h]
    have hG : Continuous fun x : Plane => |M| * max x.2 0 + |F₀ x.1 - F₀ s.1| := by fun_prop
    have hlim : Tendsto (fun x : Plane => |M| * max x.2 0 + |F₀ x.1 - F₀ s.1|) (𝓝 s) (𝓝 0) := by
      have := hG.tendsto s
      simpa [max_eq_right (not_lt.1 h)] using this
    rw [ContinuousAt, e, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) hlim
    rw [Real.dist_eq]
    unfold closeUp
    split_ifs with hx
    · have h1 := hb x hx
      have h2 : M * x.2 ≤ |M| * max x.2 0 := by
        rw [max_eq_left hx.le]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hx.le
      have h3 := abs_sub_le (F x) (F₀ x.1) (F₀ s.1)
      linarith
    · have : 0 ≤ |M| * max x.2 0 := by positivity
      linarith

end CleanHRT.Rival
