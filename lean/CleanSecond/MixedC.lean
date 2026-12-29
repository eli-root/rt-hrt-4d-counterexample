import CleanSecond.MixedB

/-! The displacement along the null generators satisfies the bounds of `MixedB`, and the limit of the
area of one displaced surface against the same density on the undisplaced box. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.Mixed

variable {g : Fin 4 → ℝ → ℝ} {δ C : ℝ}

lemma pd_measurable (i : Fin 2) (f : Plane → ℝ) : Measurable (pd i f) :=
  measurable_fderiv_apply_const ℝ f _

lemma ext_measurable (hg : Teeth g) (I) : Measurable (ext (removed g I)) ∧
    Measurable (ext (added g I)) := by
  have r : ContDiff ℝ ∞ (removed g I) := by unfold removed; exact ContDiff.sum fun i _ => hg.smooth i
  have rc : HasCompactSupport (removed g I) := by
    have h0 := hg.compact 0
    have h1 := hg.compact 1
    by_cases i0 : (0 : Fin 4) ∈ I <;> by_cases i1 : (1 : Fin 4) ∈ I
    · rw [show removed g I = 0 from funext fun y => by simp [rem_eq, i0, i1]]
      exact HasCompactSupport.zero
    · rw [show removed g I = g 1 from funext fun y => by simp [rem_eq, i0, i1]]; exact h1
    · rw [show removed g I = g 0 from funext fun y => by simp [rem_eq, i0, i1]]; exact h0
    · rw [show removed g I = g 0 + g 1 from funext fun y => by simp [rem_eq, i0, i1]]
      exact h0.add h1
  exact ⟨(ext_contDiff r rc).continuous.measurable,
    (ext_contDiff (added_smooth hg I) (added_compact hg I)).continuous.measurable⟩

lemma ext_cont {a : ℝ → ℝ} (L : LinB a δ C) : ContDiff ℝ 2 (ext a) := ext_contDiff L.smooth L.compact

/-- `1/z - 1/Z`. -/
def mm (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ :=
  h ^ 2 * ext (removed g I) s * bq (added g I) s / (2 * s.2)

/-- The coordinate displacement along the generator. -/
def cc (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ :=
  affineShift g h I s / (1 - pd 1 (baseGraph g h I) s / (2 * s.2) * affineShift g h I s)

/-- `Y - y`. -/
def pp (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ :=
  cc g h I s * (pd 0 (baseGraph g h I) s / 2)

lemma pd_base (L : LinPack g δ C) (h : ℝ) (I) (i : Fin 2) (s : Plane) :
    pd i (baseGraph g h I) s = -h * pd i (ext (added g I)) s := by
  unfold pd baseGraph
  rw [fderiv_const_mul ((ext_cont (L.add I)).differentiable (by norm_num) s)]
  rfl

lemma bl_eq (L : LinPack g δ C) (h : ℝ) (I) {s : Plane} (hs : s ∈ upper) :
    pd 1 (baseGraph g h I) s / (2 * s.2) * affineShift g h I s = s.2 * mm g h I s := by
  have hz : s.2 ≠ 0 := ne_of_gt hs
  rw [pd_base L]; unfold affineShift mm bq; field_simp

/-- Two factors that are each small away from different sets. -/
lemma mm_bound (L : LinPack g δ C) (h : ℝ) (I) {s : Plane} (hs : s ∈ upper) :
    |mm g h I s| ≤ h ^ 2 * C ^ 2 / rho s ^ 2 := by
  have hz : 0 < s.2 := hs
  have r := one_le_rho s
  have rp := rhoS_pos s
  have zr := snd_le_rho s
  have c := L.C0
  have key : |ext (removed g I) s| * |bq (added g I) s| ≤ C ^ 2 * s.2 / rho s ^ 2 := by
    by_cases n : Near δ (removed g I) s
    · have n' : ¬ Near δ (added g I) s := fun H => L.sep I I s ⟨n, H⟩
      calc _ ≤ C * (C * s.2 / rho s ^ 3) :=
            mul_le_mul ((L.rem I).v s hs) ((L.add I).fb s hs n') (abs_nonneg _) c
        _ = C ^ 2 * s.2 / rho s ^ 3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ r (by norm_num))
    · calc _ ≤ (C * s.2 ^ 3 / rho s ^ 4) * C :=
            mul_le_mul ((L.rem I).fv s hs n) ((L.add I).b s hs) (abs_nonneg _) (by positivity)
        _ = C ^ 2 * s.2 / rho s ^ 2 * (s.2 ^ 2 / rho s ^ 2) := by field_simp
        _ ≤ C ^ 2 * s.2 / rho s ^ 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]
            exact pow_le_pow_left₀ hz.le zr 2
        _ = _ := mul_one _
  unfold mm
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (show 0 < 2 * s.2 by positivity),
    mul_assoc]
  calc _ ≤ h ^ 2 * (C ^ 2 * s.2 / rho s ^ 2) / (2 * s.2) := by gcongr
    _ = h ^ 2 * C ^ 2 / rho s ^ 2 * (1/2) := by field_simp
    _ ≤ h ^ 2 * C ^ 2 / rho s ^ 2 * 1 := by gcongr; norm_num
    _ = _ := mul_one _

lemma AdY (L : LinPack g δ C) (I) {s : Plane} (hs : s ∈ upper) :
    |ext (removed g I) s| * |pd 0 (ext (added g I)) s| ≤ C ^ 2 * s.2 ^ 2 / rho s ^ 3 := by
  have hz : 0 < s.2 := hs
  have r := one_le_rho s
  have rp := rhoS_pos s
  have zr := snd_le_rho s
  have c := L.C0
  by_cases n : Near δ (removed g I) s
  · have n' : ¬ Near δ (added g I) s := fun H => L.sep I I s ⟨n, H⟩
    calc _ ≤ C * (C * s.2 ^ 2 / rho s ^ 3) :=
          mul_le_mul ((L.rem I).v s hs) ((L.add I).fd s hs n' 0) (abs_nonneg _) c
      _ = _ := by ring
  · calc _ ≤ (C * s.2 ^ 3 / rho s ^ 4) * C :=
          mul_le_mul ((L.rem I).fv s hs n) ((L.add I).d s hs 0) (abs_nonneg _) (by positivity)
      _ = C ^ 2 * s.2 ^ 2 / rho s ^ 3 * (s.2 / rho s) := by field_simp
      _ ≤ C ^ 2 * s.2 ^ 2 / rho s ^ 3 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one rp]; exact zr
      _ = _ := mul_one _

/-- `|bλ| ≤ 1/2`. -/
lemma zm_le (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2) (I) {s : Plane}
    (hs : s ∈ upper) : |s.2 * mm g h I s| ≤ 1 / 2 := by
  have hz : 0 < s.2 := hs
  have r := one_le_rho s
  have rp := rhoS_pos s
  have : s.2 ≤ rho s ^ 2 := by nlinarith [snd_le_rho s]
  rw [abs_mul, abs_of_pos hz]
  calc _ ≤ rho s ^ 2 * (h ^ 2 * C ^ 2 / rho s ^ 2) :=
        mul_le_mul this (mm_bound L h I hs) (abs_nonneg _) (by positivity)
    _ = h ^ 2 * C ^ 2 := by field_simp
    _ ≤ _ := small

lemma disp (hg : Teeth g) (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2) (I) :
    Disp (mm g h I) (pp g h I) (h ^ 2 * C ^ 2) := by
  obtain ⟨mr, ma⟩ := ext_measurable hg I
  have mz : Measurable fun s : Plane => 2 * s.2 := measurable_snd.const_mul 2
  have ml : Measurable (affineShift g h I) := mr.const_mul (-h)
  refine ⟨by positivity, small, ?_, ?_, fun s hs => mm_bound L h I hs, fun s hs => ?_⟩
  · exact ((mr.const_mul (h^2)).mul ((pd_measurable 1 _).div measurable_snd)).div mz
  · exact (ml.div ((((pd_measurable 1 _).div mz).mul ml).const_sub 1)).mul
      ((pd_measurable 0 _).div_const 2)
  · have hz : 0 < s.2 := hs
    have rp := rhoS_pos s
    have b := (abs_le.1 (zm_le L small I hs)).2
    have den : 1 / 2 ≤ |1 - s.2 * mm g h I s| := by
      rw [abs_of_pos (by linarith)]; linarith
    have d0 : 0 < |1 - s.2 * mm g h I s| := by linarith
    have k := AdY L I hs
    unfold pp cc
    rw [bl_eq L h I hs, pd_base L, abs_mul, abs_div, div_mul_eq_mul_div, div_le_iff₀ d0]
    have e : |affineShift g h I s| * |(-h * pd 0 (ext (added g I)) s / 2)|
        = h ^ 2 * (|ext (removed g I) s| * |pd 0 (ext (added g I)) s|) / 2 := by
      unfold affineShift
      rw [abs_mul, abs_div, abs_mul, abs_neg, abs_two, ← sq_abs h]; ring
    rw [e]
    calc h ^ 2 * (|ext (removed g I) s| * |pd 0 (ext (added g I)) s|) / 2
        ≤ h ^ 2 * (C ^ 2 * s.2 ^ 2 / rho s ^ 3) / 2 := by gcongr
      _ = h ^ 2 * C ^ 2 * s.2 ^ 2 / rho s ^ 3 * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left den (by positivity)

/-- The cut on the displaced point, in the form of `MixedB`. -/
lemma cut_iff (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2) (I) {s : Plane}
    (hs : s ∈ upper) {ε : ℝ} (hε : 0 < ε) :
    nullPoint (baseGraph g h I) (affineShift g h I s) s ∈ cutoffBox ε ↔
      Ub (mm g h I) (pp g h I) ε s := by
  have hz : 0 < s.2 := hs
  have b := (abs_le.1 (zm_le L small I hs)).2
  have d0 : 0 < 1 - s.2 * mm g h I s := by linarith
  have e3 : nullPoint (baseGraph g h I) (affineShift g h I s) s 3 = s.2 / (1 - s.2 * mm g h I s) := by
    have e := bl_eq L h I hs
    change s.2 + affineShift g h I s / (1 - pd 1 (baseGraph g h I) s / (2 * s.2) * affineShift g h I s)
      * (pd 1 (baseGraph g h I) s / 2) = _
    have e' : affineShift g h I s * (pd 1 (baseGraph g h I) s / 2) = s.2 * (s.2 * mm g h I s) := by
      rw [← e]; field_simp
    rw [e, div_mul_eq_mul_div, e']
    field_simp
    ring
  have e2 : nullPoint (baseGraph g h I) (affineShift g h I s) s 2 = s.1 + pp g h I s := rfl
  have q : 1 / s.2 - mm g h I s = (1 - s.2 * mm g h I s) / s.2 := by field_simp
  unfold cutoffBox Ub
  rw [mem_ofPred_eq, e3, e2, q, and_assoc]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [le_div_iff₀ d0, div_le_div_iff₀ hz hε]; constructor <;> intro <;> linarith
  · rw [div_le_div_iff₀ d0 hε, le_div_iff₀ hz]; constructor <;> intro <;> linarith

/-! ### The density -/

/-- The loss of area along the generator, `λ² |σ|² / 2`. -/
def EE (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (s : Plane) : ℝ :=
  affineShift g h I s ^ 2 * shearSq (baseGraph g h I) s / 2

lemma shearSq_measurable (f : Plane → ℝ) : Measurable (shearSq f) := by
  have e : ∀ i j, Measurable fun s => shear f s i j := fun i j => by
    simp only [shear, Matrix.of_apply]
    refine ((pd_measurable i _).sub ?_).div_const 2
    split_ifs
    · exact (pd_measurable 1 _).div measurable_snd
    · exact measurable_const
  unfold shearSq
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact (((e 0 0).mul (e 0 0)).add ((e 0 1).mul (e 1 0))).add
    (((e 1 0).mul (e 0 1)).add ((e 1 1).mul (e 1 1)))

lemma shearSq_le {f : Plane → ℝ} {s : Plane} {k : ℝ}
    (h1 : ∀ i j, |pd i (pd j f) s| ≤ k) (h2 : |pd 1 f s / s.2| ≤ k) : |shearSq f s| ≤ 4 * k ^ 2 := by
  have k0 : 0 ≤ k := (abs_nonneg _).trans h2
  have e : ∀ i j, |shear f s i j| ≤ k := fun i j => by
    simp only [shear, Matrix.of_apply]
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    refine (abs_sub _ _).trans ?_
    have : |if i = j then pd 1 f s / s.2 else 0| ≤ k := by split_ifs; exacts [h2, by simpa using k0]
    linarith [h1 i j]
  have p : ∀ i j a b, |shear f s i j * shear f s a b| ≤ k ^ 2 := fun i j a b => by
    rw [abs_mul, sq]; exact mul_le_mul (e i j) (e a b) (abs_nonneg _) k0
  unfold shearSq
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have a := abs_le.1 (p 0 0 0 0)
  have b := abs_le.1 (p 0 1 1 0)
  have c := abs_le.1 (p 1 0 0 1)
  have d := abs_le.1 (p 1 1 1 1)
  rw [abs_le]; constructor <;> linarith

lemma EE_eq (L : LinPack g δ C) (h : ℝ) (I) (s : Plane) :
    EE g h I s = h ^ 4 * (ext (removed g I) s ^ 2 * shearSq (ext (added g I)) s) / 2 := by
  have t : shear (baseGraph g h I) s = -h • shear (ext (added g I)) s :=
    shear_smul _ (ext_cont (L.add I)) _
  unfold EE affineShift
  simp only [shearSq, t, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
  ring

/-- The loss is small, and integrable against the area weight. -/
lemma EE_bound (L : LinPack g δ C) (h : ℝ) (I) {s : Plane} (hs : s ∈ upper) :
    |EE g h I s| ≤ 2 * h ^ 4 * C ^ 4 ∧ |EE g h I s * w s| ≤ 2 * h ^ 4 * C ^ 4 * (rho s ^ 4)⁻¹ := by
  have hz : 0 < s.2 := hs
  have r := one_le_rho s
  have rp := rhoS_pos s
  have zr := snd_le_rho s
  have c := L.C0
  have key : ext (removed g I) s ^ 2 * |shearSq (ext (added g I)) s|
      ≤ 4 * C ^ 4 * (s.2 ^ 2 / rho s ^ 4) := by
    by_cases n : Near δ (removed g I) s
    · have n' : ¬ Near δ (added g I) s := fun H => L.sep I I s ⟨n, H⟩
      have q : |shearSq (ext (added g I)) s| ≤ 4 * (C * s.2 / rho s ^ 2) ^ 2 :=
        shearSq_le ((L.add I).fdd s hs n') (((L.add I).fb s hs n').trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ r (by norm_num))))
      have v : ext (removed g I) s ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((L.rem I).v s hs) 2
      calc _ ≤ C ^ 2 * (4 * (C * s.2 / rho s ^ 2) ^ 2) :=
            mul_le_mul v q (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    · have q : |shearSq (ext (added g I)) s| ≤ 4 * C ^ 2 :=
        shearSq_le ((L.add I).dd s hs) ((L.add I).b s hs)
      have v : ext (removed g I) s ^ 2 ≤ (C * s.2 ^ 3 / rho s ^ 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((L.rem I).fv s hs n) 2
      calc _ ≤ (C * s.2 ^ 3 / rho s ^ 4) ^ 2 * (4 * C ^ 2) :=
            mul_le_mul v q (abs_nonneg _) (by positivity)
        _ = 4 * C ^ 4 * (s.2 ^ 2 / rho s ^ 4) * (s.2 ^ 4 / rho s ^ 4) := by field_simp
        _ ≤ 4 * C ^ 4 * (s.2 ^ 2 / rho s ^ 4) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hz.le zr 4
        _ = _ := mul_one _
  have e : |EE g h I s| ≤ 2 * h ^ 4 * C ^ 4 * (s.2 ^ 2 / rho s ^ 4) := by
    rw [EE_eq L, abs_div, abs_two, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ h ^ 4 by positivity),
      abs_of_nonneg (sq_nonneg (ext (removed g I) s))]
    calc _ ≤ h ^ 4 * (4 * C ^ 4 * (s.2 ^ 2 / rho s ^ 4)) / 2 := by gcongr
      _ = _ := by ring
  constructor
  · refine e.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_one _))
    rw [div_le_one (by positivity)]
    calc s.2 ^ 2 ≤ rho s ^ 2 := pow_le_pow_left₀ hz.le zr 2
      _ ≤ _ := pow_le_pow_right₀ r (by norm_num)
  · rw [abs_mul, abs_of_nonneg (w_nonneg s)]
    calc _ ≤ 2 * h ^ 4 * C ^ 4 * (s.2 ^ 2 / rho s ^ 4) * w s :=
          mul_le_mul_of_nonneg_right e (w_nonneg s)
      _ = _ := by unfold w; field_simp

lemma EE_measurable (hg : Teeth g) (h : ℝ) (I) : Measurable (EE g h I) :=
  ((((ext_measurable hg I).1.const_mul (-h)).pow_const 2).mul (shearSq_measurable _)).div_const 2

lemma EE_int (hg : Teeth g) (L : LinPack g δ C) (h : ℝ) (I) :
    IntegrableOn (fun s => EE g h I s * w s) upper := by
  refine (rho4_int.const_mul (2 * h ^ 4 * C ^ 4)).integrableOn.mono'
    ((EE_measurable hg h I).mul w_measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  exact (EE_bound L h I hs).2

/-- Area element of the displaced surface. -/
lemma density_eq (hg : Teeth g) (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2)
    (I) {s : Plane} (hs : s ∈ upper) :
    areaDensity (fun s => nullPoint (baseGraph g h I) (affineShift g h I s) s) s
      = (1 - EE g h I s) * w s ∧ 0 ≤ (1 - EE g h I s) * w s := by
  have b := (abs_le.1 (zm_le L small I hs)).2
  have hf : ContDiff ℝ 2 (baseGraph g h I) := contDiff_const.mul (ext_cont (L.add I))
  have dl : DifferentiableAt ℝ (affineShift g h I) s :=
    (contDiff_const.mul (ext_cont (L.rem I))).differentiable (by norm_num) s
  have p : 0 ≤ 1 - EE g h I s := by
    have a := (abs_le.1 (EE_bound L h I hs).1).2
    have : 2 * h ^ 4 * C ^ 4 = 2 * (h ^ 2 * C ^ 2) ^ 2 := by ring
    have h0 : 0 ≤ h ^ 2 * C ^ 2 := by positivity
    nlinarith
  have p' : (0:ℝ) ≤ (1 + affineShift g h I s • shear (baseGraph g h I) s).det := by
    rw [det_one_add_shear hf.contDiffAt (baseGraph_expansion hg h I hs)]; exact p
  refine ⟨?_, mul_nonneg p (w_nonneg s)⟩
  rw [areaDensity_nullDeform hf.contDiffAt dl hs (by rw [bl_eq L h I hs]; linarith), abs_of_nonneg p',
    det_one_add_shear hf.contDiffAt (baseGraph_expansion hg h I hs)]
  unfold EE w
  rw [div_eq_mul_inv]

/-- The area of the displaced surface at the cutoff, as an integral over the generators. -/
lemma displaced_eq (hg : Teeth g) (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2)
    (I) {ε : ℝ} (hε : 0 < ε) : displacedArea g h I ε
      = ∫ s in upper, ch (Ub (mm g h I) (pp g h I) ε s) * ((1 - EE g h I s) * w s) := by
  let U : Set Plane := {s | Ub (mm g h I) (pp g h I) ε s}
  let F : Plane → ℝ := fun s => (1 - EE g h I s) * w s
  have D := disp hg L small I
  have mU : MeasurableSet U := Ub_measurable D.mm D.mψ ε
  have mF : Measurable F := ((EE_measurable hg h I).const_sub 1).mul w_measurable
  have mS : MeasurableSet (upper ∩ U) := isOpen_upper.measurableSet.inter mU
  have area : (nullDeform (baseGraph g h I) (affineShift g h I)).area ε
      = ∫⁻ s in upper ∩ U, ENNReal.ofReal (F s) := by
    unfold Surface.area
    rw [tsum_eq_single 0]
    · have e : (nullDeform (baseGraph g h I) (affineShift g h I)).D' 0 ∩
          (nullDeform (baseGraph g h I) (affineShift g h I)).φ 0 ⁻¹' cutoffBox ε = upper ∩ U := by
        ext s
        simp only [nullDeform, ite_true, mem_inter_iff, mem_preimage]
        exact and_congr_right fun hs => cut_iff L small I hs hε
      rw [e]
      exact setLIntegral_congr_fun mS fun s hs =>
        congrArg ENNReal.ofReal (density_eq hg L small I hs.1).1
    · intro n hn
      simp [nullDeform, hn]
  unfold displacedArea
  rw [area, ← integral_eq_lintegral_of_nonneg_ae ?_ mF.aestronglyMeasurable,
    ← setIntegral_indicator mU]
  · refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ U
    · change U.indicator F s = ch (s ∈ U) * F s
      rw [indicator_of_mem hs, ch_t hs, one_mul]
    · change U.indicator F s = ch (s ∈ U) * F s
      rw [indicator_of_notMem hs, ch_f hs, zero_mul]
  · filter_upwards [ae_restrict_mem mS] with s hs
    exact (density_eq hg L small I hs.1).2

/-- The same density on the undisplaced box. -/
def boxInt (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) (ε : ℝ) : ℝ :=
  ∫ s in upper, ch (Ub 0 0 ε s) * ((1 - EE g h I s) * w s)

/-- The displacement at the edge has a limit on every generator. -/
lemma mm_lim (L : LinPack g δ C) (h : ℝ) (I) (y : ℝ) :
    ∃ J, Tendsto (fun z => mm g h I (y, z)) (𝓝[>] 0) (𝓝 J) := by
  have c := L.C0
  by_cases hy : y ∈ Metric.thickening δ (tsupport (added g I))
  · refine ⟨0, squeeze_zero_norm' (a := fun z => h ^ 2 * C ^ 2 * z ^ 2) ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds L.δ0)] with z hz hδ
      have hz : 0 < z := hz
      have hs : ((y, z) : Plane) ∈ upper := hz
      have n : ¬ Near δ (removed g I) (y, z) := fun H => L.sep I I (y, z) ⟨H, hδ, hy⟩
      have r : 1 ≤ rho (y, z) ^ 4 := one_le_pow₀ (one_le_rho _)
      have a : |ext (removed g I) (y, z)| ≤ C * z ^ 3 :=
        ((L.rem I).fv _ hs n).trans (div_le_self (by positivity) r)
      have b := (L.add I).b _ hs
      unfold mm
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h),
        abs_of_pos (show 0 < 2 * (y, z).2 by simpa using hz)]
      rw [div_le_iff₀ (by simpa using hz), mul_assoc]
      calc _ ≤ h ^ 2 * ((C * z ^ 3) * C) := by gcongr
        _ ≤ h ^ 2 * ((C * z ^ 3) * C) * 2 := le_mul_of_one_le_right (by positivity) (by norm_num)
        _ = _ := by ring
    · have : Tendsto (fun z : ℝ => h ^ 2 * C ^ 2 * z ^ 2) (𝓝 0) (𝓝 (h ^ 2 * C ^ 2 * 0 ^ 2)) :=
        (tendsto_id.pow 2).const_mul _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · obtain ⟨l, hl⟩ := (L.add I).lim y hy
    have a : Tendsto (fun z : ℝ => ext (removed g I) (y, z)) (𝓝[>] 0) (𝓝 (ext (removed g I) (y, 0))) :=
      ((ext_cont (L.rem I)).continuous.comp (Continuous.prodMk_right y)).continuousWithinAt.tendsto
    refine ⟨_, ((a.mul hl).const_mul (h ^ 2 / 2)).congr fun z => ?_⟩
    unfold mm; ring

/-- **One displaced surface**: its area differs from that of the undisplaced box by the integral of the
displacement at the edge, in the limit. -/
theorem one_limit (hg : Teeth g) (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2) (I) :
    ∃ J : ℝ → ℝ, Integrable J ∧ (∀ y, Tendsto (fun z => mm g h I (y, z)) (𝓝[>] 0) (𝓝 (J y))) ∧
      Tendsto (fun ε => displacedArea g h I ε - boxInt g h I ε) (𝓝[>] 0) (𝓝 (∫ y, J y)) := by
  choose J hJ using mm_lim L h I
  have D := disp hg L small I
  have iE := EE_int hg L h I
  refine ⟨J, J_integrable D hJ, hJ, ?_⟩
  have H := (cutoff_limit D hJ).sub ((cut_exhaust D iE).sub (cut_exhaust D.zero' iE))
  rw [sub_self, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)] with ε h0 h1
  have h0 : 0 < ε := h0
  have split : ∀ {m ψ : Plane → ℝ}, Disp m ψ (h ^ 2 * C ^ 2) →
      ∫ s in upper, ch (Ub m ψ ε s) * ((1 - EE g h I s) * w s)
        = (∫ s in upper, ch (Ub m ψ ε s) * w s)
          - ∫ s in upper, ch (Ub m ψ ε s) * (EE g h I s * w s) := fun {m ψ} D => by
    rw [← integral_sub (Ub_int D h0 (le_of_lt h1))]
    · refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only; ring
    · refine iE.norm.mono' (((ch_measurable (Ub_measurable D.mm D.mψ ε)).mul
        ((EE_measurable hg h I).mul w_measurable)).aestronglyMeasurable) (.of_forall fun s => ?_)
      rw [norm_mul, Real.norm_of_nonneg (ch_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ch_le _)
  rw [displaced_eq hg L small I h0, boxInt, split D, split D.zero']
  ring

end CleanHRT.Mixed
