import CleanExist.NonlinearFix

/-!
# Linear operations on jets, and the edge data
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_snd

section PD
variable {U V : Plane → ℝ} {s : Plane}

theorem cda (hU : ContDiffOn ℝ 2 U upper) (hs : s ∈ upper) : ContDiffAt ℝ 2 U s :=
  hU.contDiffAt (isOpen_upper.mem_nhds hs)

theorem diff0 (hU : ContDiffOn ℝ 2 U upper) (hs : s ∈ upper) : DifferentiableAt ℝ U s :=
  (cda hU hs).differentiableAt (by norm_num)

theorem diff1 (hU : ContDiffOn ℝ 2 U upper) (hs : s ∈ upper) (i : Fin 2) :
    DifferentiableAt ℝ (pd i U) s := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ U) s := (cda hU hs).fderiv_right (by norm_num)
  exact (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem pd_add (hU : DifferentiableAt ℝ U s) (hV : DifferentiableAt ℝ V s) (i : Fin 2) :
    pd i (fun s => U s + V s) s = pd i U s + pd i V s := by
  rw [pd, fderiv_fun_add hU hV]; rfl

theorem pd_smul (hU : DifferentiableAt ℝ U s) (c : ℝ) (i : Fin 2) :
    pd i (fun s => c * U s) s = c * pd i U s := by
  rw [pd, fderiv_const_mul hU]; rfl

theorem pd_congr {U V : Plane → ℝ} (h : ∀ s ∈ upper, U s = V s) (hs : s ∈ upper) (i : Fin 2) :
    pd i U s = pd i V s := by
  have : U =ᶠ[𝓝 s] V := by
    filter_upwards [isOpen_upper.mem_nhds hs] with t ht using h t ht
  rw [pd, pd, this.fderiv_eq]

theorem pd2_add (hU : ContDiffOn ℝ 2 U upper) (hV : ContDiffOn ℝ 2 V upper) (hs : s ∈ upper)
    (i j : Fin 2) :
    pd i (pd j fun s => U s + V s) s = pd i (pd j U) s + pd i (pd j V) s := by
  rw [pd_congr (fun t ht => pd_add (diff0 hU ht) (diff0 hV ht) j) hs i,
    pd_add (diff1 hU hs j) (diff1 hV hs j)]

theorem pd2_smul (hU : ContDiffOn ℝ 2 U upper) (hs : s ∈ upper) (c : ℝ) (i j : Fin 2) :
    pd i (pd j fun s => c * U s) s = c * pd i (pd j U) s := by
  rw [pd_congr (fun t ht => pd_smul (diff0 hU ht) c j) hs i, pd_smul (diff1 hU hs j)]

end PD

/-- `HasJets` with the jets collected in one function: `0..5` are `y, z, yy, yz, zz, w`. -/
def HJ (U : Plane → ℝ) (j : Fin 6 → AA) (G : AA) : Prop :=
  HasJets U (j 0) (j 1) (j 2) (j 3) (j 4) (j 5) G

theorem HJ.add {U V : Plane → ℝ} {j k : Fin 6 → AA} {G H : AA} (hU : HJ U j G) (hV : HJ V k H) :
    HJ (fun s => U s + V s) (j + k) (G + H) where
  smooth := hU.smooth.add hV.smooth
  y s hs := by
    rw [pd_add (diff0 hU.smooth hs) (diff0 hV.smooth hs), Pi.add_apply, lam_add, ← hU.y s hs,
      ← hV.y s hs, Complex.ofReal_add]
  z s hs := by
    rw [pd_add (diff0 hU.smooth hs) (diff0 hV.smooth hs), Pi.add_apply, lam_add, ← hU.z s hs,
      ← hV.z s hs, Complex.ofReal_add]
  yy s hs := by
    rw [pd2_add hU.smooth hV.smooth hs, Pi.add_apply, lam_add, ← hU.yy s hs,
      ← hV.yy s hs, ← Complex.ofReal_add, mul_add]
  yz s hs := by
    rw [pd2_add hU.smooth hV.smooth hs, Pi.add_apply, lam_add, ← hU.yz s hs,
      ← hV.yz s hs, ← Complex.ofReal_add, mul_add]
  zy s hs := by
    rw [pd2_add hU.smooth hV.smooth hs, Pi.add_apply, lam_add, ← hU.zy s hs,
      ← hV.zy s hs, ← Complex.ofReal_add, mul_add]
  zz s hs := by
    rw [pd2_add hU.smooth hV.smooth hs, Pi.add_apply, lam_add, ← hU.zz s hs,
      ← hV.zz s hs, ← Complex.ofReal_add, mul_add]
  w s hs := by
    rw [pd_add (diff0 hU.smooth hs) (diff0 hV.smooth hs), Pi.add_apply, lam_add, ← hU.w s hs,
      ← hV.w s hs, ← Complex.ofReal_add, add_div, mul_add]
  src := by
    rw [← hU.src, ← hV.src]; simp only [Pi.add_apply]; module

theorem HJ.smul {U : Plane → ℝ} {j : Fin 6 → AA} {G : AA} (hU : HJ U j G) (c : ℝ) :
    HJ (fun s => c * U s) ((c : ℂ) • j) ((c : ℂ) • G) where
  smooth := contDiffOn_const.mul hU.smooth
  y s hs := by
    rw [pd_smul (diff0 hU.smooth hs), Pi.smul_apply, lam_smul, ← hU.y s hs, Complex.ofReal_mul]
  z s hs := by
    rw [pd_smul (diff0 hU.smooth hs), Pi.smul_apply, lam_smul, ← hU.z s hs, Complex.ofReal_mul]
  yy s hs := by
    rw [pd2_smul hU.smooth hs, Pi.smul_apply, lam_smul, ← hU.yy s hs, ← Complex.ofReal_mul,
      mul_left_comm]
  yz s hs := by
    rw [pd2_smul hU.smooth hs, Pi.smul_apply, lam_smul, ← hU.yz s hs, ← Complex.ofReal_mul,
      mul_left_comm]
  zy s hs := by
    rw [pd2_smul hU.smooth hs, Pi.smul_apply, lam_smul, ← hU.zy s hs, ← Complex.ofReal_mul,
      mul_left_comm]
  zz s hs := by
    rw [pd2_smul hU.smooth hs, Pi.smul_apply, lam_smul, ← hU.zz s hs, ← Complex.ofReal_mul,
      mul_left_comm]
  w s hs := by
    rw [pd_smul (diff0 hU.smooth hs), Pi.smul_apply, lam_smul, ← hU.w s hs, ← Complex.ofReal_mul,
      mul_div_assoc, mul_left_comm]
  src := by
    rw [← hU.src]; simp only [Pi.smul_apply]; module

theorem HJ.congr {U V : Plane → ℝ} {j : Fin 6 → AA} {G : AA} (hU : HJ U j G)
    (h : ∀ s, V s = U s) : HJ V j G := by
  rwa [show V = U from funext h]

/-- Reference extension of scalar edge data. -/
def refE (e : ℝ → ℝ) (s : Plane) : ℝ := e s.1 / (1 + s.2 ^ 2) ^ 2

/-- Jets of finite combinations of the profiles, linear in the coefficients. -/
theorem data_comb (hD : DataJets) {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ C > 0, ∀ h : ℝ, 0 ≤ h → ∀ c : Fin 4 → ℝ, (∀ i, |c i| ≤ h) →
      ∃ j : Fin 6 → AA, ∃ G : AA, HJ (refE fun y => ∑ i, c i * g i y) j G ∧
        (∀ a, IsHerm (j a)) ∧ IsHerm G ∧ ‖j‖ ≤ C * h ∧ ‖G‖ ≤ C * h := by
  have h0 : ∀ i, ∃ j : Fin 6 → AA, ∃ G : AA, HJ (refE (g i)) j G ∧ (∀ a, IsHerm (j a)) ∧
      IsHerm G := by
    intro i
    obtain ⟨jy, jz, jyy, jyz, jzz, jw, G, hH, hJ⟩ := hD (g i) (hg.smooth i) (hg.compact i)
    refine ⟨![jy, jz, jyy, jyz, jzz, jw], G, hJ, ?_, hH G (by simp)⟩
    intro a
    fin_cases a <;> exact hH _ (by simp)
  choose j G hJ hj hG using h0
  refine ⟨∑ i, (‖j i‖ + ‖G i‖) + 1, by positivity, fun h hh c hc => ?_⟩
  refine ⟨((c 0 : ℂ) • j 0 + (c 1 : ℂ) • j 1) + ((c 2 : ℂ) • j 2 + (c 3 : ℂ) • j 3),
    ((c 0 : ℂ) • G 0 + (c 1 : ℂ) • G 1) + ((c 2 : ℂ) • G 2 + (c 3 : ℂ) • G 3), ?_, ?_, ?_, ?_, ?_⟩
  · refine ((((hJ 0).smul (c 0)).add ((hJ 1).smul (c 1))).add
      (((hJ 2).smul (c 2)).add ((hJ 3).smul (c 3)))).congr fun s => ?_
    simp only [refE, Fin.sum_univ_four]; ring
  · intro a
    exact (((hj 0 a).smul _).add ((hj 1 a).smul _)).add (((hj 2 a).smul _).add ((hj 3 a).smul _))
  · exact (((hG 0).smul _).add ((hG 1).smul _)).add (((hG 2).smul _).add ((hG 3).smul _))
  · have hb : ∀ i, ‖(c i : ℂ) • j i‖ ≤ h * ‖j i‖ := fun i => by
      rw [norm_smul, Complex.norm_real]; gcongr; exact hc i
    have := norm_add_le ((c 0 : ℂ) • j 0 + (c 1 : ℂ) • j 1) ((c 2 : ℂ) • j 2 + (c 3 : ℂ) • j 3)
    have := norm_add_le ((c 0 : ℂ) • j 0) ((c 1 : ℂ) • j 1)
    have := norm_add_le ((c 2 : ℂ) • j 2) ((c 3 : ℂ) • j 3)
    have hp : ∀ i, 0 ≤ h * ‖G i‖ := fun i => by positivity
    rw [Fin.sum_univ_four]
    linarith [hb 0, hb 1, hb 2, hb 3, hp 0, hp 1, hp 2, hp 3]
  · have hb : ∀ i, ‖(c i : ℂ) • G i‖ ≤ h * ‖G i‖ := fun i => by
      rw [norm_smul, Complex.norm_real]; gcongr; exact hc i
    have := norm_add_le ((c 0 : ℂ) • G 0 + (c 1 : ℂ) • G 1) ((c 2 : ℂ) • G 2 + (c 3 : ℂ) • G 3)
    have := norm_add_le ((c 0 : ℂ) • G 0) ((c 1 : ℂ) • G 1)
    have := norm_add_le ((c 2 : ℂ) • G 2) ((c 3 : ℂ) • G 3)
    have hp : ∀ i, 0 ≤ h * ‖j i‖ := fun i => by positivity
    rw [Fin.sum_univ_four]
    linarith [hb 0, hb 1, hb 2, hb 3, hp 0, hp 1, hp 2, hp 3]

/-- Coefficients of the edge data. -/
def cU (h τ : ℝ) (I : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  if i ∈ ({0, 1} : Finset (Fin 4)) \ I then h * τ else
    if i ∈ ({2, 3} : Finset (Fin 4)) ∩ I then -h else 0
def cV (h τ : ℝ) (I : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  if i ∈ ({0, 1} : Finset (Fin 4)) \ I then -h else
    if i ∈ ({2, 3} : Finset (Fin 4)) ∩ I then h * τ else 0

theorem sum_two (A B : Finset (Fin 4)) (hAB : Disjoint A B) (a b : ℝ) (G : Fin 4 → ℝ) :
    ∑ i, (if i ∈ A then a else if i ∈ B then b else 0) * G i
      = a * ∑ i ∈ A, G i + b * ∑ i ∈ B, G i := by
  have : ∀ i, (if i ∈ A then a else if i ∈ B then b else 0) * G i
      = (if i ∈ A then a * G i else 0) + (if i ∈ B then b * G i else 0) := by
    intro i
    by_cases hA : i ∈ A
    · simp [hA, Finset.disjoint_left.1 hAB hA]
    · by_cases hB : i ∈ B <;> simp [hA, hB]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

theorem disj_AB (I : Finset (Fin 4)) :
    Disjoint (({0, 1} : Finset (Fin 4)) \ I) (({2, 3} : Finset (Fin 4)) ∩ I) :=
  Finset.disjoint_of_subset_left Finset.sdiff_subset
    (Finset.disjoint_of_subset_right Finset.inter_subset_left (by decide))

theorem uEdge_eq (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (y : ℝ) :
    uEdge g h τ I y = ∑ i, cU h τ I i * g i y := by
  simp only [cU]
  rw [sum_two _ _ (disj_AB I), uEdge, removed, added]; ring

theorem vEdge_eq (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (y : ℝ) :
    vEdge g h τ I y = ∑ i, cV h τ I i * g i y := by
  simp only [cV]
  rw [sum_two _ _ (disj_AB I), vEdge, removed, added]; ring

theorem abs_cU {h τ : ℝ} (hh : 0 ≤ h) (hτ : τ ∈ Icc (0 : ℝ) 1) (I : Finset (Fin 4)) (i : Fin 4) :
    |cU h τ I i| ≤ h := by
  have : h * τ ≤ h := mul_le_of_le_one_right hh hτ.2
  have h3 : 0 ≤ h * τ := mul_nonneg hh hτ.1
  unfold cU; split_ifs <;> simp [abs_of_nonneg, *]

theorem abs_cV {h τ : ℝ} (hh : 0 ≤ h) (hτ : τ ∈ Icc (0 : ℝ) 1) (I : Finset (Fin 4)) (i : Fin 4) :
    |cV h τ I i| ≤ h := by
  have : h * τ ≤ h := mul_le_of_le_one_right hh hτ.2
  have h3 : 0 ≤ h * τ := mul_nonneg hh hτ.1
  unfold cV; split_ifs <;> simp [abs_of_nonneg, *]

end CleanHRT
