import CleanSecond.RayE

/-! Piece C, part F: the hypotheses `Hyp` from the bounds of the linear solution. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray

lemma ext_cd {a : ℝ → ℝ} {δ C : ℝ} (L : LinB a δ C) : ContDiff ℝ 2 (ext a) :=
  ext_contDiff L.smooth L.compact

lemma pd_cd {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) : ContDiff ℝ 1 (pd i f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact h.clm_apply contDiff_const

lemma gr_le {Q : Plane → ℝ} {s : Plane} {c : ℝ} (h : ∀ i, |pd i Q s| ≤ c) : ‖gr Q s‖ ≤ c :=
  norm_prod_le_iff.2 ⟨h 0, h 1⟩

lemma dgr_le {Q : Plane → ℝ} {s : Plane} {c : ℝ} (hQ : ContDiff ℝ 2 Q)
    (h : ∀ i j, |pd i (pd j Q) s| ≤ c) : ‖fderiv ℝ (gr Q) s‖ ≤ 2 * c := by
  have d (j : Fin 2) := ((pd_cd hQ j).differentiable (by norm_num) s).hasFDerivAt
  have H : HasFDerivAt (gr Q) ((fderiv ℝ (pd 0 Q) s).prod (fderiv ℝ (pd 1 Q) s)) s := (d 0).prodMk (d 1)
  rw [H.fderiv, ContinuousLinearMap.opNorm_prod]
  exact norm_prod_le_iff.2 ⟨opn (h 0 0) (h 1 0), opn (h 0 1) (h 1 1)⟩

lemma lip_fderiv {f : Plane → ℝ} {c : ℝ} (hf : ContDiff ℝ 2 f)
    (h : ∀ s ∈ upper, ∀ i j, |pd i (pd j f) s| ≤ c) {s t : Plane} (hs : s ∈ upper) (ht : t ∈ upper) :
    ‖fderiv ℝ f t - fderiv ℝ f s‖ ≤ 4 * c * ‖t - s‖ := by
  have cv : Convex ℝ upper := convex_halfSpace_gt (f := fun s : Plane => s.2) (by constructor <;> simp) 0
  have k (j : Fin 2) : |(fderiv ℝ f t - fderiv ℝ f s) (pbasis j)| ≤ 2 * c * ‖t - s‖ :=
    cv.norm_image_sub_le_of_norm_fderiv_le (f := pd j f)
      (fun x _ => (pd_cd hf j).differentiable (by norm_num) x)
      (fun x hx => opn (h x hx 0 j) (h x hx 1 j)) hs ht
  exact (opn (k 0) (k 1)).trans_eq (by ring)

lemma bq_cd {a : ℝ → ℝ} {δ C : ℝ} (L : LinB a δ C) {s : Plane} (hs : s ∈ upper) :
    ContDiffAt ℝ 1 (bq a) s :=
  (pd_cd (ext_cd L) 1).contDiffAt.div contDiff_snd.contDiffAt (ne_of_gt hs)

/-- `β = bq / 2`. -/
def be (a : ℝ → ℝ) (s : Plane) : ℝ := bq a s / 2

lemma be_cd {a : ℝ → ℝ} {δ C : ℝ} (L : LinB a δ C) {s : Plane} (hs : s ∈ upper) :
    ContDiffAt ℝ 1 (be a) s := (bq_cd L hs).div_const 2

lemma dbe_le {a : ℝ → ℝ} {δ C : ℝ} (L : LinB a δ C) {s : Plane} (hs : s ∈ upper) {c : ℝ}
    (h0 : |pd 0 (bq a) s| ≤ c) (h1 : |pd 1 (bq a) s| ≤ c) : ‖fderiv ℝ (be a) s‖ ≤ c := by
  have d := ((bq_cd L hs).differentiableAt one_ne_zero).hasFDerivAt.mul_const (2⁻¹ : ℝ)
  have e : be a = fun s => bq a s * 2⁻¹ := by funext s; simp [be, div_eq_mul_inv]
  rw [e, d.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [opn h0 h1]

lemma be_le {a : ℝ → ℝ} {s : Plane} {c : ℝ} (h : |bq a s| ≤ c) : |be a s| ≤ c := by
  rw [be, abs_div, abs_two]; linarith [abs_nonneg (bq a s)]

lemma TT_cd {P B : Plane → ℝ} {h : ℝ} {s : Plane} (hP : ContDiffAt ℝ 1 P s) (hB : ContDiffAt ℝ 1 B s)
    (hn : 1 - h ^ 2 * (P s * B s) ≠ 0) : ContDiffAt ℝ 1 (TT P B h) s :=
  hP.div (contDiffAt_const.sub (contDiffAt_const.mul (hP.mul hB))) hn

theorem hyp_of {a d : ℝ → ℝ} {δ C R M h : ℝ} (La : LinB a δ C) (Ld : LinB d δ C) (hC : 0 ≤ C)
    (sep : ∀ s, ¬ (Near δ a s ∧ Near δ d s)) (hR : ∀ s ∈ upper, Near δ d s → rho s ≤ R)
    (h1M : 1 ≤ M) (hCM : C ≤ M) (hRM : R ≤ M) (h0 : 0 < h)
    (hh : h ^ 2 * (24 * M ^ 12) ^ 6 ≤ 1 / 100) :
    Hyp (ext a) (ext d) (TT (ext a) (be d) h) h (24 * M ^ 12) := by
  have hM0 : 0 < M := one_pos.trans_le h1M
  have hP2 := ext_cd La
  have hQ2 := ext_cd Ld
  have up (n : ℕ) (hn : n ≤ 12) : M ^ n ≤ M ^ 12 := by gcongr
  have p12 : 1 ≤ M ^ 12 := one_le_pow₀ h1M
  have K1 : 1 ≤ 24 * M ^ 12 := by linarith
  have MK : M ≤ M ^ 12 := le_self_pow₀ h1M (by norm_num)
  have sm (n : ℕ) (hn : n ≤ 12) : h ^ 2 * M ^ n ≤ 1 / 2 := by
    have : M ^ n ≤ (24 * M ^ 12) ^ 6 :=
      ((up n hn).trans (by linarith)).trans (le_self_pow₀ K1 (by norm_num))
    calc _ ≤ h ^ 2 * (24 * M ^ 12) ^ 6 := by gcongr
      _ ≤ _ := hh.trans (by norm_num)
  have hh1 : h ≤ 1 := by
    have := sm 0 (by norm_num)
    rw [pow_zero, mul_one] at this
    exact (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) |> (le_abs_self h).trans)
  have dP (s) : DifferentiableAt ℝ (ext a) s := hP2.differentiable (by norm_num) s
  have dB {s : Plane} (hs : s ∈ upper) : DifferentiableAt ℝ (be d) s :=
    (be_cd Ld hs).differentiableAt one_ne_zero
  have hP0 : ∀ s ∈ upper, |ext a s| ≤ M := fun s hs => (La.v s hs).trans hCM
  have hP1 : ∀ s ∈ upper, ‖fderiv ℝ (ext a) s‖ ≤ 2 * M := fun s hs =>
    opn ((La.d s hs 0).trans hCM) ((La.d s hs 1).trans hCM)
  have hQ1 : ∀ s ∈ upper, ‖fderiv ℝ (ext d) s‖ ≤ 2 * M := fun s hs =>
    opn ((Ld.d s hs 0).trans hCM) ((Ld.d s hs 1).trans hCM)
  have hB0 : ∀ s ∈ upper, |be d s| ≤ M := fun s hs => be_le ((Ld.b s hs).trans hCM)
  refine ⟨h0, K1, hh, hP2, hQ2, fun s hs => ?_, fun s hs => (hP1 s hs).trans (by linarith),
    fun s hs => (hQ1 s hs).trans (by linarith), fun s hs t ht => ?_, fun s hs t ht => ?_,
    fun s hs => ?_⟩
  · refine TT_cd (hP2.of_le (by norm_num)).contDiffAt (be_cd Ld hs) (ne_of_gt ?_)
    have h2 : |ext a s * be d s| ≤ M ^ 2 := by
      rw [abs_mul, sq]; have := hP0 s hs; have := hB0 s hs; gcongr
    have h3 : h ^ 2 * (ext a s * be d s) ≤ h ^ 2 * M ^ 2 := by
      gcongr; exact (le_abs_self _).trans h2
    linarith [sm 2 (by norm_num)]
  · refine (lip_fderiv hP2 (fun s hs i j => (La.dd s hs i j).trans hCM) hs ht).trans ?_
    gcongr; norm_num
  · refine (lip_fderiv hQ2 (fun s hs i j => (Ld.dd s hs i j).trans hCM) hs ht).trans ?_
    gcongr; norm_num
  have hz : 0 < s.2 := hs
  have hr := rhoS_pos s
  have hr1 := one_le_rho s
  by_cases hn : Near δ d s
  · -- near the support of `d`, away from that of `a`
    left
    have hna : ¬ Near δ a s := fun h => sep s ⟨h, hn⟩
    have rM : rho s ≤ M := (hR s hs hn).trans hRM
    have zM : s.2 ≤ M := (snd_le_rho s).trans rM
    have q0 : |ext a s| ≤ M * s.2 ^ 3 := by
      refine (La.fv s hs hna).trans ((div_le_self (by positivity) (one_le_pow₀ hr1)).trans ?_)
      gcongr
    have q1 (i) : |pd i (ext a) s| ≤ M * s.2 ^ 2 := by
      refine (La.fd s hs hna i).trans ((div_le_self (by positivity) (one_le_pow₀ hr1)).trans ?_)
      gcongr
    have hz2 : M ≤ 2 * M ^ 2 / s.2 := by
      rw [le_div_iff₀ hz]
      calc M * s.2 ≤ M * M := by gcongr
        _ ≤ _ := by nlinarith
    have hz3 : C / s.2 ≤ 2 * M ^ 2 / s.2 := by
      gcongr
      nlinarith
    have k1 : ‖fderiv ℝ (be d) s‖ ≤ 2 * M ^ 2 / s.2 :=
      dbe_le Ld hs ((Ld.by' s hs).trans (hCM.trans hz2)) ((Ld.bz s hs).trans hz3)
    have hm : h ^ 2 * (M * s.2 ^ 3 * M) ≤ 1 / 2 := by
      calc _ ≤ h ^ 2 * (M * M ^ 3 * M) := by gcongr
        _ = h ^ 2 * M ^ 5 := by ring
        _ ≤ _ := sm 5 (by norm_num)
    obtain ⟨t1, t2, t3, t4⟩ := TT_bound (dP s) (dB hs) h0.le hh1 q0 (opn (q1 0) (q1 1)) (hB0 s hs) k1 hm
    have zp (m n : ℕ) (hmn : m + n ≤ 12) : M ^ m * s.2 ^ n ≤ M ^ 12 := by
      calc _ ≤ M ^ m * M ^ n := by gcongr
        _ = M ^ (m + n) := by ring
        _ ≤ _ := up _ hmn
    refine ⟨rM.trans (by linarith), t1.trans ?_, t2.trans ?_, (gr_le fun i => (Ld.d s hs i).trans hCM).trans
      (by linarith), (dgr_le hQ2 fun i j => (Ld.dd s hs i j).trans hCM).trans (by linarith),
      t3.trans ?_, t4.trans ?_⟩
    · calc _ = 2 * M * s.2 ^ 3 := by ring
        _ ≤ _ := by gcongr; linarith
    · calc _ = 8 * (M ^ 1 * s.2 ^ 0 + M ^ 4 * s.2 ^ 3) * s.2 ^ 2 := by field_simp; norm_num
        _ ≤ 8 * (M ^ 12 + M ^ 12) * s.2 ^ 2 := by
          gcongr
          · exact zp _ _ (by norm_num)
          · exact zp _ _ (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · calc _ = 2 * (M ^ 3 * s.2 ^ 3) * h ^ 2 * s.2 ^ 3 := by ring
        _ ≤ 24 * M ^ 12 * h ^ 2 * s.2 ^ 3 := by
          gcongr
          · norm_num
          · exact zp _ _ (by norm_num)
    · calc _ = (8 * (M ^ 3 * s.2 ^ 3) + 8 * (M ^ 6 * s.2 ^ 6) + 4 * (M ^ 3 * s.2 ^ 3)
              + 4 * (M ^ 4 * s.2 ^ 3)) * h ^ 2 * s.2 ^ 2 := by field_simp; ring
        _ ≤ _ := by
          gcongr
          linarith [zp 3 3 (by norm_num), zp 6 6 (by norm_num), zp 4 3 (by norm_num)]
  · -- away from the support of `d`
    right
    have y0 : 0 ≤ s.2 / rho s ^ 3 := by positivity
    have q (i) : |pd i (ext d) s| ≤ M * (s.2 ^ 2 / rho s ^ 3) := by
      refine (Ld.fd s hs hn i).trans ?_
      rw [mul_div_assoc]; gcongr
    have qq (i j) : |pd i (pd j (ext d)) s| ≤ M * (s.2 / rho s ^ 2) := by
      refine (Ld.fdd s hs hn i j).trans ?_
      rw [mul_div_assoc]; gcongr
    have y1 : s.2 / rho s ^ 3 ≤ 1 / rho s ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc s.2 * rho s ^ 2 ≤ rho s * rho s ^ 2 := by gcongr; exact snd_le_rho s
        _ = _ := by ring
    have y2 : 1 / rho s ^ 2 ≤ 1 / rho s := by
      gcongr; exact le_self_pow₀ hr1 (by norm_num)
    have k0 : |be d s| ≤ M * (s.2 / rho s ^ 3) := by
      refine be_le ((Ld.fb s hs hn).trans ?_)
      rw [mul_div_assoc]; gcongr
    have k1 : ‖fderiv ℝ (be d) s‖ ≤ M * (1 / rho s) := by
      refine dbe_le Ld hs ((Ld.fby s hs hn).trans ?_) ((Ld.fbz s hs hn).trans ?_)
      · rw [mul_div_assoc]; exact mul_le_mul hCM (y1.trans y2) y0 hM0.le
      · rw [div_eq_mul_one_div]; gcongr
    have y3 : 1 / rho s ≤ 1 := (div_le_one hr).2 hr1
    have hr0 : 0 < 1 / rho s := by positivity
    have y4 := y1.trans y2
    refine ⟨?_, ?_, (gr_le q).trans ?_, (dgr_le hQ2 qq).trans ?_, ?_⟩
    rotate_left 2
    · gcongr; linarith
    · rw [← mul_assoc]; gcongr; linarith
    all_goals clear y1 y2 q qq
    all_goals generalize s.2 / rho s ^ 3 = y at *
    all_goals generalize 1 / rho s = r at *
    all_goals
      have hm : h ^ 2 * (M * (M * y)) ≤ 1 / 2 := by
        calc _ ≤ h ^ 2 * (M * (M * 1)) := by gcongr; linarith
          _ = h ^ 2 * M ^ 2 := by ring
          _ ≤ _ := sm 2 (by norm_num)
      obtain ⟨t1, t2, t3, t4⟩ := TT_bound (dP s) (dB hs) h0.le hh1 (hP0 s hs) (hP1 s hs) k0 k1 hm
    · refine ⟨t3.trans ?_, t4.trans ?_⟩
      · calc _ = 2 * M ^ 3 * h ^ 2 * y := by ring
          _ ≤ _ := by gcongr <;> norm_num
      · have z1 : M ^ 5 * (r * y) ≤ M ^ 5 * (1 * r) := by gcongr
        calc _ = h ^ 2 * (12 * (M ^ 3 * y) + 4 * (M ^ 5 * (r * y)) + 2 * (M ^ 3 * r)) := by ring
          _ ≤ h ^ 2 * (12 * (M ^ 3 * r) + 4 * (M ^ 5 * (1 * r)) + 2 * (M ^ 3 * r)) := by gcongr
          _ = (14 * M ^ 3 + 4 * M ^ 5) * h ^ 2 * r := by ring
          _ ≤ _ := by gcongr; linarith [up 3 (by norm_num), up 5 (by norm_num)]
    · exact t1.trans (by linarith)
    · refine t2.trans ?_
      calc _ = 8 * M ^ 1 + 4 * (M ^ 3 * r) := by ring
        _ ≤ 8 * M ^ 1 + 4 * (M ^ 3 * 1) := by gcongr
        _ ≤ _ := by linarith [up 1 (by norm_num), up 3 (by norm_num)]

end Ray
end CleanHRT
