import CleanExist.EndsCalc

/-! # Piece B: an interior gradient estimate for the Laplacian on a square -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Reflection `(a, b) ↦ (a, -b)`. -/
def reflT : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
/-- Swap `(a, b) ↦ (b, a)`. -/
def swapT : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma reflT_apply (x : Plane) : reflT x = (x.1, -x.2) := rfl
lemma swapT_apply (x : Plane) : swapT x = (x.2, x.1) := rfl

/-- The barrier on the half square. -/
def sqb (α β d : ℝ) (x : Plane) : ℝ := α * (x.1 ^ 2 + x.2 * (2 * d - x.2)) + β * (x.2 * (d - x.2))

lemma sqb_cd (α β d : ℝ) : ContDiff ℝ 2 (sqb α β d) := by unfold sqb; fun_prop

lemma sqb_00 (α β d : ℝ) (x : Plane) : pd 0 (pd 0 (sqb α β d)) x = 2 * α := by
  have h : pd 0 (sqb α β d) = fun x => 2 * α * x.1 := by
    ext x
    refine pd0_of_line (cd2_diff (sqb_cd α β d).contDiffAt) ?_
    exact (((((hasDerivAt_id x.1).pow 2).add_const _).const_mul α).add_const _).congr_deriv
      (by simp; ring)
  rw [h]
  exact pd0_of_line (by fun_prop) (((hasDerivAt_id x.1).const_mul _).congr_deriv (by simp))

lemma sqb_d1 (α β d : ℝ) (a t : ℝ) : HasDerivAt (fun t => sqb α β d (a, t))
    (α * (2 * d - 2 * t) + β * (d - 2 * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * (2 * d - t)) (2 * d - 2 * t) t :=
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub (2 * d))).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun t : ℝ => t * (d - t)) (d - 2 * t) t :=
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub d)).congr_deriv (by simp; ring)
  exact ((h1.const_add (a ^ 2)).const_mul α).add (h2.const_mul β)

lemma sqb_11 (α β d : ℝ) (x : Plane) : pd 1 (pd 1 (sqb α β d)) x = -(2 * α) - 2 * β := by
  have h : pd 1 (sqb α β d) = fun x => α * (2 * d - 2 * x.2) + β * (d - 2 * x.2) := by
    ext x
    exact pd1_of_line (cd2_diff (sqb_cd α β d).contDiffAt) (sqb_d1 α β d x.1 x.2)
  rw [h]
  refine pd1_of_line (by fun_prop) ?_
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x.2 :=
    ((hasDerivAt_id x.2).const_mul 2).congr_deriv (by simp)
  exact (((h1.const_sub (2 * d)).const_mul α).add ((h1.const_sub d).const_mul β)).congr_deriv
    (by ring)

lemma deriv_le_of_right {g : ℝ → ℝ} {g' d : ℝ} (hd : 0 < d) (hg : HasDerivAt g g' 0) (h0 : g 0 = 0)
    (h : ∀ t, 0 < t → t < d → g t ≤ 0) : g' ≤ 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (by simp)).1
    (hg.hasDerivWithinAt)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with t ht
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (h t ht.1 ht.2) ht.1.le

/-- One-sided form, centred at the origin. -/
lemma grad_aux {F : Plane → ℝ} {d A B : ℝ} (hd : 0 < d)
    (hF : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d → ContDiffAt ℝ 2 F x)
    (hA : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d → |F x| ≤ A)
    (hB : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d → |pd 0 (pd 0 F) x + pd 1 (pd 1 F) x| ≤ B) :
    pd 1 F 0 ≤ 2 * A / d + B * d / 2 := by
  have h00 : |(0 : Plane).1| ≤ d := by simpa using hd.le
  have h01 : |(0 : Plane).2| ≤ d := by simpa using hd.le
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 h00 h01)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 h00 h01)
  have key : ∀ B' > B, pd 1 F 0 ≤ 2 * A / d + B' * d / 2 := by
    intro B' hB'
    set β := sqb (A / d ^ 2) (B' / 2) d with hβ
    set φ : Plane → ℝ := fun x => 1 / 2 * F x + ((-(1 / 2)) * F (0 + reflT x) + (-1) * β x) with hφ
    have hrefl : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d →
        |(0 + reflT x : Plane).1| ≤ d ∧ |(0 + reflT x : Plane).2| ≤ d := by
      intro x h1 h2; simpa [reflT_apply] using ⟨h1, h2⟩
    have hβcd : ∀ x, ContDiffAt ℝ 2 β x := fun x => (sqb_cd _ _ _).contDiffAt
    have hRcd : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d → ContDiffAt ℝ 2 (fun x => F (0 + reflT x)) x :=
      fun x h1 h2 => cd2_comp_affine reflT 0 x (hF _ (hrefl x h1 h2).1 (hrefl x h1 h2).2)
    have hφcd : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d → ContDiffAt ℝ 2 φ x := fun x h1 h2 =>
      (contDiffAt_const.mul (hF x h1 h2)).add
        ((contDiffAt_const.mul (hRcd x h1 h2)).add (contDiffAt_const.mul (hβcd x)))
    have hAd : 0 ≤ A / d ^ 2 := by positivity
    have hAd' : A / d ^ 2 * d ^ 2 = A := by field_simp
    set S : Set Plane := Icc (-d) d ×ˢ Icc 0 d with hS
    have hSm : ∀ x ∈ S, |x.1| ≤ d ∧ |x.2| ≤ d := fun x hx =>
      ⟨abs_le.2 hx.1, abs_le.2 ⟨by linarith [hx.2.1], hx.2.2⟩⟩
    have hle : ∀ x ∈ S, φ x ≤ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨x₀, hx₀, h₀⟩ := hc
      obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact S).exists_isMaxOn
        ⟨x₀, hx₀⟩ (fun x hx => (hφcd x (hSm x hx).1 (hSm x hx).2).continuousAt.continuousWithinAt)
      have hpos : 0 < φ x₁ := h₀.trans_le (hmax hx₀)
      obtain ⟨m1, m2⟩ := hSm x₁ hx₁
      obtain ⟨r1, r2⟩ := hrefl x₁ m1 m2
      have hF1 := (abs_le.1 (hA x₁ m1 m2)).2
      have hF2 := (abs_le.1 (hA _ r1 r2)).1
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := hx₁
      have hb : β x₁ < A := by simp only [hφ] at hpos; linarith
      have hb1 : A / d ^ 2 * (x₁.1 ^ 2 + x₁.2 * (2 * d - x₁.2)) ≤ β x₁ := by
        have : 0 ≤ B' / 2 * (x₁.2 * (d - x₁.2)) :=
          mul_nonneg (by linarith) (mul_nonneg u3 (by linarith))
        simp only [hβ, sqb]; linarith
      have v1 : x₁.2 ≠ 0 := by
        intro h
        have e : (0 + reflT x₁ : Plane) = x₁ := by
          rw [zero_add, reflT_apply, h, neg_zero, ← h]
        have hbn : 0 ≤ β x₁ := by
          refine le_trans (mul_nonneg hAd ?_) hb1
          rw [h]; nlinarith [sq_nonneg x₁.1]
        simp only [hφ, e] at hpos; linarith
      have big : d ^ 2 ≤ x₁.1 ^ 2 + x₁.2 * (2 * d - x₁.2) → False := fun h => by
        have := mul_le_mul_of_nonneg_left h hAd
        linarith
      have v2 : x₁.2 ≠ d := fun h => big (by rw [h]; nlinarith [sq_nonneg x₁.1])
      have v3 : x₁.1 ≠ d := fun h => big (by rw [h]; nlinarith [mul_nonneg u3 (by linarith : 0 ≤ 2 * d - x₁.2)])
      have v4 : x₁.1 ≠ -d := fun h => big (by rw [h]; nlinarith [mul_nonneg u3 (by linarith : 0 ≤ 2 * d - x₁.2)])
      have hin : S ∈ 𝓝 x₁ := prod_mem_nhds
        (Icc_mem_nhds (lt_of_le_of_ne u1 v4.symm) (lt_of_le_of_ne u2 v3))
        (Icc_mem_nhds (lt_of_le_of_ne u3 v1.symm) (lt_of_le_of_ne u4 v2))
      have hloc : IsLocalMax φ x₁ := by
        filter_upwards [hin] with x hx using hmax hx
      obtain ⟨-, n0, n1, -⟩ := localMax_pd (hφcd x₁ m1 m2) hloc
      have lapR : ∀ a : Fin 2, pd a (pd a (fun x => F (0 + reflT x))) x₁
          = pd a (pd a F) (0 + reflT x₁) := by
        intro a
        have h1 := hF _ r1 r2
        rw [ends_pd_pd_eq, D2_comp_affine reflT 0 x₁ _ _ h1, ends_pd_pd_eq]
        fin_cases a
        · simp [reflT_apply, pbasis]
        · have : reflT (pbasis 1) = -pbasis 1 := by simp [reflT_apply, pbasis]
          simp only [Fin.mk_one, this, D2_eq h1, map_neg, neg_apply, neg_neg]
      have ex : ∀ a : Fin 2, pd a (pd a φ) x₁ = 1 / 2 * pd a (pd a F) x₁
          + ((-(1 / 2)) * pd a (pd a F) (0 + reflT x₁) + (-1) * pd a (pd a β) x₁) := by
        intro a
        rw [← lapR a, ← ends_pd_pd_smul (hF x₁ m1 m2), ← ends_pd_pd_smul (hRcd x₁ m1 m2),
          ← ends_pd_pd_smul (hβcd x₁), ← ends_pd_pd_add (contDiffAt_const.mul (hRcd x₁ m1 m2))
            (contDiffAt_const.mul (hβcd x₁)), ← ends_pd_pd_add (contDiffAt_const.mul (hF x₁ m1 m2))
            ((contDiffAt_const.mul (hRcd x₁ m1 m2)).add (contDiffAt_const.mul (hβcd x₁)))]
      rw [ex 0, hβ, sqb_00] at n0
      rw [ex 1, hβ, sqb_11] at n1
      have l1 := (abs_le.1 (hB x₁ m1 m2)).1
      have l2 := (abs_le.1 (hB _ r1 r2)).2
      linarith
    have hd1 : HasDerivAt (fun t : ℝ => F (0, t)) (pd 1 F 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ((0, t) : Plane)) (0, 1) 0 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0, t) : Plane)) 0
        (cd2_diff (hF 0 h00 h01)).hasFDerivAt h1
    have hd2 : HasDerivAt (fun t : ℝ => F (0, -t)) (-pd 1 F 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg 0
      have h2 : HasDerivAt (fun t : ℝ => F (0, t)) (pd 1 F 0) (-0) := by simpa using hd1
      exact (h2.comp 0 h1).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t : ℝ => φ (0, t))
        (1 / 2 * pd 1 F 0 + ((-(1 / 2)) * -pd 1 F 0
          + (-1) * (A / d ^ 2 * (2 * d - 2 * 0) + B' / 2 * (d - 2 * 0)))) 0 := by
      have := (hd1.const_mul (1 / 2 : ℝ)).add ((hd2.const_mul (-(1 / 2) : ℝ)).add
        ((sqb_d1 (A / d ^ 2) (B' / 2) d 0 0).const_mul (-1)))
      refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [hφ, reflT_apply, hβ]
    have h4 := deriv_le_of_right hd hd3 (by simp [hφ, reflT_apply, hβ, sqb]) fun t t0 t1 =>
      hle (0, t) ⟨⟨by simpa using hd.le, by simpa using hd.le⟩, ⟨t0.le, t1.le⟩⟩
    have h5 : A / d ^ 2 * (2 * d) = 2 * A / d := by field_simp
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (B + 2 * δ / d) (by have : 0 < 2 * δ / d := by positivity
                                  linarith)
  have e : (B + 2 * δ / d) * d / 2 = B * d / 2 + δ := by field_simp
  linarith

/-- **Interior gradient estimate.** -/
theorem grad_bound {φ : Plane → ℝ} {s : Plane} {d A B : ℝ} (hd : 0 < d)
    (hF : ∀ x : Plane, |x.1 - s.1| ≤ d → |x.2 - s.2| ≤ d → ContDiffAt ℝ 2 φ x)
    (hA : ∀ x : Plane, |x.1 - s.1| ≤ d → |x.2 - s.2| ≤ d → |φ x| ≤ A)
    (hB : ∀ x : Plane, |x.1 - s.1| ≤ d → |x.2 - s.2| ≤ d →
      |pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x| ≤ B) (a : Fin 2) :
    |pd a φ s| ≤ 2 * A / d + B * d / 2 := by
  have main : ∀ T : Plane →L[ℝ] Plane, (∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d →
        |(T x).1| ≤ d ∧ |(T x).2| ≤ d) →
      ((T (pbasis 0) = pbasis 0 ∧ T (pbasis 1) = pbasis 1) ∨
        (T (pbasis 0) = pbasis 1 ∧ T (pbasis 1) = pbasis 0)) →
      ∀ δ : ℝ, |δ| = 1 → δ * fderiv ℝ φ s (T (pbasis 1)) ≤ 2 * A / d + B * d / 2 := by
    intro T hT hT' δ hδ
    have hm : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d →
        |(s + T x).1 - s.1| ≤ d ∧ |(s + T x).2 - s.2| ≤ d := fun x h1 h2 => by
      simpa using hT x h1 h2
    have hcd : ∀ x : Plane, |x.1| ≤ d → |x.2| ≤ d → ContDiffAt ℝ 2 (fun x => φ (s + T x)) x :=
      fun x h1 h2 => cd2_comp_affine T s x (hF _ (hm x h1 h2).1 (hm x h1 h2).2)
    have h := grad_aux (F := fun x => δ * φ (s + T x)) (A := A) (B := B) hd
      (fun x h1 h2 => contDiffAt_const.mul (hcd x h1 h2))
      (fun x h1 h2 => by
        simp only [abs_mul, hδ, one_mul]; exact hA _ (hm x h1 h2).1 (hm x h1 h2).2)
      (fun x h1 h2 => by
        obtain ⟨m1, m2⟩ := hm x h1 h2
        have hb := hB _ m1 m2
        rw [ends_pd_pd_smul (hcd x h1 h2), ends_pd_pd_smul (hcd x h1 h2), ← mul_add, abs_mul, hδ, one_mul,
          ends_pd_pd_eq, ends_pd_pd_eq, D2_comp_affine T s x _ _ (hF _ m1 m2),
          D2_comp_affine T s x _ _ (hF _ m1 m2)]
        rcases hT' with ⟨e0, e1⟩ | ⟨e0, e1⟩
        · rw [e0, e1]; exact hb
        · rw [e0, e1, add_comm]; exact hb)
    have h0 : |(0 : Plane).1| ≤ d ∧ |(0 : Plane).2| ≤ d := by simpa using hd.le
    have hφ0 : DifferentiableAt ℝ φ (s + T 0) := cd2_diff (hF _ (hm 0 h0.1 h0.2).1 (hm 0 h0.1 h0.2).2)
    rw [ends_pd_smul (cd2_diff (hcd 0 h0.1 h0.2))] at h
    unfold pd at h
    rw [fderiv_comp_affine T s 0 _ hφ0] at h
    simpa using h
  have fin : ∀ x : ℝ, (∀ δ : ℝ, |δ| = 1 → δ * x ≤ 2 * A / d + B * d / 2) →
      |x| ≤ 2 * A / d + B * d / 2 := fun x h => by
    have h1 := h 1 (by simp)
    have h2 := h (-1) (by simp)
    rw [abs_le]; constructor <;> linarith
  fin_cases a
  · have := fin _ (main swapT (fun x h1 h2 => ⟨h2, h1⟩) (Or.inr ⟨rfl, rfl⟩))
    exact this
  · have := fin _ (main (ContinuousLinearMap.id ℝ Plane) (fun x h1 h2 => ⟨h1, h2⟩) (Or.inl ⟨rfl, rfl⟩))
    exact this

end CleanHRT
