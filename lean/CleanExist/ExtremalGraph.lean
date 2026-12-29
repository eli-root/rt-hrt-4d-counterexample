import CleanExist.ExtremalPatch

/-!
# The graph equation makes the graph extremal

`pieceC`. The tangential coefficients are computed from the graph equation: `b^y = 0` and
`b^z = -(2/z) det γ`; then all four components of the bracket vanish.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.Extremal

section Calculus
variable {f g : Plane → ℝ} {s : Plane}

lemma pd_congr (h : f =ᶠ[𝓝 s] g) (i : Fin 2) : pd i f s = pd i g s := by
  unfold pd; rw [h.fderiv_eq]

lemma pd_neg (i : Fin 2) : pd i (fun x => -f x) s = -pd i f s := by
  unfold pd; rw [fderiv_fun_neg]; rfl

lemma pd_const (c : ℝ) (i : Fin 2) : pd i (fun _ => c) s = 0 := by simp [pd]

lemma pd_sqrt (hf : DifferentiableAt ℝ f s) (h0 : f s ≠ 0) (i : Fin 2) :
    pd i (fun x => √(f x)) s = pd i f s / (2 * √(f s)) := by
  unfold pd; rw [(hf.hasFDerivAt.sqrt h0).fderiv]; simp; ring

lemma pd_div (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (h0 : g s ≠ 0)
    (i : Fin 2) : pd i (fun x => f x / g x) s = (pd i f s * g s - f s * pd i g s) / g s ^ 2 := by
  have h1 : pd i f s = pd i (fun x => f x / g x) s * g s + f s / g s * pd i g s := by
    have hq : DifferentiableAt ℝ (fun x => f x / g x) s := by
      simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)
    rw [← pd_mul hq hg]
    refine pd_congr ?_ i
    filter_upwards [hg.continuousAt.eventually_ne h0] with x hx
    field_simp
  rw [h1]; field_simp; ring

end Calculus

/-- The tangential coefficients, with the derivatives carried out. -/
lemma bb_eq {φ : Plane → Bulk} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (hd : 0 < fdet φ s)
    (hz : 0 < φ s 3) (i : Fin 2) :
    bb φ s i = ∑ j, (pd j (adjG φ i j) s - adjG φ i j s * pd j (fdet φ) s / (2 * fdet φ s)
      - 2 * adjG φ i j s * pd j (fun s' => φ s' 3) s / φ s 3) := by
  have da := fun i j => (adjG_contDiffAt h i j).differentiableAt (by norm_num)
  have dd := (fdet_contDiffAt h).differentiableAt (by norm_num)
  have d3 := (comp_contDiffAt h 3).differentiableAt (by norm_num)
  have hw := (Real.sqrt_pos.2 hd).ne'
  have hw2 : fdet φ s = √(fdet φ s) ^ 2 := (Real.sq_sqrt hd.le).symm
  have hz' := hz.ne'
  have e : ∀ j, pd j (cf φ i j) s = _ := fun j => by
    have e2 : cf φ i j = fun x => adjG φ i j x / (√(fdet φ x) * (φ x 3 * φ x 3)) := by
      funext x; simp only [cf, pow_two]
    rw [e2, pd_div (da i j) ((dd.sqrt hd.ne').fun_mul (d3.fun_mul d3))
      (mul_ne_zero hw (mul_ne_zero hz' hz')), pd_mul (dd.sqrt hd.ne') (d3.fun_mul d3),
      pd_mul d3 d3, pd_sqrt dd hd.ne']
  rw [bb, e, e, Fin.sum_univ_two]
  have q : ∀ x, x / (2 * fdet φ s) = x / (2 * √(fdet φ s) ^ 2) := fun x => by rw [← hw2]
  rw [q, q]
  generalize √(fdet φ s) = w at *
  field_simp
  ring

/-- The graph as a map. -/
def gmap (f : Plane → ℝ × ℝ) (s : Plane) : Bulk := ofUV (f s).1 (f s).2 s.1 s.2

lemma pd_fst (i : Fin 2) (s : Plane) : pd i (fun s : Plane => s.1) s = if i = 0 then 1 else 0 := by
  unfold pd
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := s)).fderiv]; fin_cases i <;> simp [pbasis]

lemma pd_snd (i : Fin 2) (s : Plane) : pd i (fun s : Plane => s.2) s = if i = 1 then 1 else 0 := by
  unfold pd
  rw [(hasFDerivAt_snd (𝕜 := ℝ) (p := s)).fderiv]; fin_cases i <;> simp [pbasis]

section Graph
variable {f : Plane → ℝ × ℝ} {s : Plane}

lemma fgram_gmap (hf : ContDiffAt ℝ 2 f s) (i j : Fin 2) :
    fgram (gmap f) s i j = (if i = j then 1 else 0) + qq f i j s := by
  have h := hf.differentiableAt (by norm_num)
  have e : ∀ i, fderiv ℝ (gmap f) s (pbasis i)
      = ofUV (pd i (fu f) s) (pd i (fv f) s) (pbasis i).1 (pbasis i).2 := fun i => by
    have h1 : pd i (fu f) s = (fderiv ℝ f s (pbasis i)).1 := by
      unfold pd fu; rw [h.hasFDerivAt.fst.fderiv]; rfl
    have h2 : pd i (fv f) s = (fderiv ℝ f s (pbasis i)).2 := by
      unfold pd fv; rw [h.hasFDerivAt.snd.fderiv]; rfl
    rw [h1, h2]; exact ofUV_hasFDerivAt h _
  rw [fgram, e, e, mink_ofUV, qq]
  fin_cases i <;> fin_cases j <;> simp [pbasis] <;> ring

lemma gmap_contDiffAt (hf : ContDiffAt ℝ 2 f s) : ContDiffAt ℝ 2 (gmap f) s := by
  have h1 : ContDiffAt ℝ 2 (fun s => (f s).1) s := hf.fst
  have h2 : ContDiffAt ℝ 2 (fun s => (f s).2) s := hf.snd
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simpa [gmap, ofUV] using (h1.add h2).div_const 2
  · simpa [gmap, ofUV] using (h2.sub h1).div_const 2
  · simpa [gmap, ofUV] using contDiffAt_fst
  · simpa [gmap, ofUV] using contDiffAt_snd

/-- Derivatives of the Gram matrix of a graph. -/
lemma pd_fgram_gmap (hf : ContDiffAt ℝ 2 f s) (k i j : Fin 2) :
    pd k (fun x => fgram (gmap f) x i j) s
      = -(pd k (pd i (fu f)) s * pd j (fv f) s + pd i (fu f) s * pd k (pd j (fv f)) s
        + (pd k (pd i (fv f)) s * pd j (fu f) s + pd i (fv f) s * pd k (pd j (fu f)) s)) / 2 := by
  have hu : ContDiffAt ℝ 2 (fu f) s := hf.fst
  have hv : ContDiffAt ℝ 2 (fv f) s := hf.snd
  have pu := fun i => pd_differentiable hu i
  have pv := fun i => pd_differentiable hv i
  have e : (fun x => fgram (gmap f) x i j) =ᶠ[𝓝 s] fun x => (if i = j then (1:ℝ) else 0)
      + (-1 / 2) * (pd i (fu f) x * pd j (fv f) x + pd i (fv f) x * pd j (fu f) x) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    rw [fgram_gmap hx, qq]; ring
  have d1 := (pu i).fun_mul (pv j)
  have d2 := (pv i).fun_mul (pu j)
  rw [pd_congr e, pd_add (differentiableAt_const _) ((differentiableAt_const _).fun_mul (d1.fun_add d2)),
    pd_const, pd_mul (differentiableAt_const _) (d1.fun_add d2), pd_const, pd_add d1 d2,
    pd_mul (pu i) (pv j), pd_mul (pv i) (pu j)]
  ring

lemma pd_fdet {φ : Plane → Bulk} (h : ContDiffAt ℝ 2 φ s) (k : Fin 2) :
    pd k (fdet φ) s = pd k (fun x => fgram φ x 0 0) s * fgram φ s 1 1
      + fgram φ s 0 0 * pd k (fun x => fgram φ x 1 1) s
      - 2 * fgram φ s 0 1 * pd k (fun x => fgram φ x 0 1) s := by
  have d := fun i j => (fgram_contDiffAt h i j).differentiableAt (by norm_num)
  have e : fdet φ = fun x => fgram φ x 0 0 * fgram φ x 1 1 + -(fgram φ x 0 1 * fgram φ x 0 1) := by
    funext x; simp only [fdet]; ring
  rw [e, pd_add ((d 0 0).fun_mul (d 1 1)) ((d 0 1).fun_mul (d 0 1)).fun_neg, pd_neg,
    pd_mul (d 0 0) (d 1 1), pd_mul (d 0 1) (d 0 1)]
  ring

/-- For a solution of the graph equation the tangential coefficients are those of the graph
equation. -/
lemma bb_gmap (hf : ContDiffAt ℝ 2 f s) (hd : 0 < fdet (gmap f) s) (hz : 0 < s.2)
    (hu : graphOp f (fu f) s = 0) (hv : graphOp f (fv f) s = 0) :
    bb (gmap f) s 0 = 0 ∧ bb (gmap f) s 1 = -2 * fdet (gmap f) s / s.2 := by
  have hg := gmap_contDiffAt hf
  have cu : ContDiffAt ℝ 2 (fu f) s := hf.fst
  have cv : ContDiffAt ℝ 2 (fv f) s := hf.snd
  have e3 : (fun s' => gmap f s' 3) = fun s' => s'.2 := by funext x; simp [gmap, ofUV]
  have hz3 : gmap f s 3 = s.2 := congrFun e3 s
  have a00 : adjG (gmap f) 0 0 = fun x => fgram (gmap f) x 1 1 := by funext x; simp [adjG]
  have a11 : adjG (gmap f) 1 1 = fun x => fgram (gmap f) x 0 0 := by funext x; simp [adjG]
  have a01 : adjG (gmap f) 0 1 = fun x => -fgram (gmap f) x 0 1 := by funext x; simp [adjG]
  have a10 : adjG (gmap f) 1 0 = fun x => -fgram (gmap f) x 0 1 := by funext x; simp [adjG]
  have hdet : fdet (gmap f) s = fgram (gmap f) s 0 0 * fgram (gmap f) s 1 1
    - fgram (gmap f) s 0 1 ^ 2 := rfl
  rw [bb_eq hg hd (by rw [hz3]; exact hz), bb_eq hg hd (by rw [hz3]; exact hz)]
  simp only [Fin.sum_univ_two, a00, a01, a10, a11, pd_neg, pd_fdet hg, pd_fgram_gmap hf, e3, hz3,
    pd_snd, ← pd_comm cu, ← pd_comm cv]
  have hd' := hd.ne'
  have hz' := hz.ne'
  have g00 := fgram_gmap hf 0 0
  have g01 := fgram_gmap hf 0 1
  have g11 := fgram_gmap hf 1 1
  simp only [qq, ite_true, zero_ne_one, ite_false] at g00 g01 g11
  simp only [graphOp, qq] at hu hv
  rw [g00, g01, g11] at hdet ⊢
  generalize fdet (gmap f) s = d at *
  generalize pd 0 (fu f) s = u0 at *
  generalize pd 1 (fu f) s = u1 at *
  generalize pd 0 (fv f) s = v0 at *
  generalize pd 1 (fv f) s = v1 at *
  generalize pd 0 (pd 0 (fu f)) s = u00 at *
  generalize pd 0 (pd 1 (fu f)) s = u01 at *
  generalize pd 1 (pd 1 (fu f)) s = u11 at *
  generalize pd 0 (pd 0 (fv f)) s = v00 at *
  generalize pd 0 (pd 1 (fv f)) s = v01 at *
  generalize pd 1 (pd 1 (fv f)) s = v11 at *
  generalize s.2 = z at *
  clear g00 g01 g11 hd hg cu cv hz3 e3 a00 a01 a10 a11 hf
  constructor
  · have clr : ∀ A0 A1 B C D0 D1 : ℝ, (A0 - B * D0 / (2 * d) - 2 * B * 0 / z)
        + (A1 - C * D1 / (2 * d) - 2 * C * 1 / z)
        = (2 * d * (A0 + A1 - 2 * C * z⁻¹) - B * D0 - C * D1) / (2 * d) := by
      intros; field_simp; ring
    simp only [ite_true, ite_false, zero_ne_one]
    rw [clr, div_eq_zero_iff]
    left
    subst hdet
    linear_combination ((1 + -(u1 * v1 + v1 * u1) / 2) * v0 - (0 + -(u0 * v1 + v0 * u1) / 2) * v1) * hu
      + ((1 + -(u1 * v1 + v1 * u1) / 2) * u0 - (0 + -(u0 * v1 + v0 * u1) / 2) * u1) * hv
  · have clr : ∀ A0 A1 B C D0 D1 : ℝ, (A0 - B * D0 / (2 * d) - 2 * B * 0 / z)
        + (A1 - C * D1 / (2 * d) - 2 * C * 1 / z) - -2 * d / z
        = (2 * d * (A0 + A1 - 2 * C * z⁻¹ + 2 * d * z⁻¹) - B * D0 - C * D1) / (2 * d) := by
      intros; field_simp; ring
    simp only [ite_true, ite_false, zero_ne_one]
    rw [← sub_eq_zero, clr, div_eq_zero_iff]
    left
    subst hdet
    linear_combination ((1 + -(u0 * v0 + v0 * u0) / 2) * v1 - (0 + -(u0 * v1 + v0 * u1) / 2) * v0) * hu
      + ((1 + -(u0 * v0 + v0 * u0) / 2) * u1 - (0 + -(u0 * v1 + v0 * u1) / 2) * u0) * hv

lemma ddc_lin {φ : Plane → Bulk} {μ : Fin 4} {c c' : ℝ} (hf : ContDiffAt ℝ 2 f s)
    (h : ∀ x, φ x μ = c * fu f x + c' * fv f x) (i j : Fin 2) :
    pd i (fun x => φ x μ) s = c * pd i (fu f) s + c' * pd i (fv f) s ∧
    ddc φ μ i j s = c * pd i (pd j (fu f)) s + c' * pd i (pd j (fv f)) s := by
  have hu : ContDiffAt ℝ 2 (fu f) s := hf.fst
  have hv : ContDiffAt ℝ 2 (fv f) s := hf.snd
  have key : ∀ (p q : Plane → ℝ) (x : Plane), DifferentiableAt ℝ p x → DifferentiableAt ℝ q x →
      ∀ i, pd i (fun x => c * p x + c' * q x) x = c * pd i p x + c' * pd i q x := by
    intro p q x hp hq i
    rw [pd_add ((differentiableAt_const _).fun_mul hp) ((differentiableAt_const _).fun_mul hq),
      pd_mul (differentiableAt_const _) hp, pd_mul (differentiableAt_const _) hq, pd_const, pd_const]
    ring
  simp only [ddc, h]
  refine ⟨key _ _ _ (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)) i, ?_⟩
  rw [← key _ _ _ (pd_differentiable hu j) (pd_differentiable hv j) i]
  refine pd_congr ?_ i
  filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with x h1 h2
  exact key _ _ _ (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) j

/-- All components of the bracket of a solution of the graph equation vanish. -/
lemma brk_gmap (hf : ContDiffAt ℝ 2 f s) (hd : 0 < fdet (gmap f) s) (hz : 0 < s.2)
    (hu : graphOp f (fu f) s = 0) (hv : graphOp f (fv f) s = 0) (μ : Fin 4) :
    brk (gmap f) μ s = 0 := by
  have hz3 : gmap f s 3 = s.2 := by simp [gmap, ofUV]
  have h := brk_expand (gmap_contDiffAt hf) hd (by rw [hz3]; exact hz) μ
  obtain ⟨b0, b1⟩ := bb_gmap hf hd hz hu hv
  have g00 := fgram_gmap hf 0 0
  have g01 := fgram_gmap hf 0 1
  have g11 := fgram_gmap hf 1 1
  simp only [ite_true, zero_ne_one, ite_false, zero_add] at g00 g01 g11
  have hdet : fdet (gmap f) s = fgram (gmap f) s 0 0 * fgram (gmap f) s 1 1
    - fgram (gmap f) s 0 1 ^ 2 := rfl
  rw [g00, g01, g11] at hdet
  simp only [graphOp, ← hdet] at hu hv
  have hne : √(fdet (gmap f) s) * gmap f s 3 ^ 2 ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 hd).ne' (pow_ne_zero 2 (by rw [hz3]; exact hz.ne'))
  refine (mul_eq_zero.1 (h.trans ?_)).resolve_left hne
  rw [b0, b1, g00, g01, g11, hz3]
  have c0 : ∀ x, gmap f x 0 = 1 / 2 * fu f x + 1 / 2 * fv f x := fun x => by
    simp [gmap, ofUV, fu, fv]; ring
  have c1 : ∀ x, gmap f x 1 = (-1 / 2) * fu f x + 1 / 2 * fv f x := fun x => by
    simp [gmap, ofUV, fu, fv]; ring
  have c2 : (fun x => gmap f x 2) = fun x => x.1 := by funext x; simp [gmap, ofUV]
  have c3 : (fun x => gmap f x 3) = fun x => x.2 := by funext x; simp [gmap, ofUV]
  have d2 : ∀ i j, ddc (gmap f) 2 i j s = 0 := fun i j => by
    have : pd j (fun x : Plane => x.1) = fun _ => if j = 0 then 1 else 0 := by
      funext x; exact pd_fst j x
    rw [ddc, c2, this, pd_const]
  have d3 : ∀ i j, ddc (gmap f) 3 i j s = 0 := fun i j => by
    have : pd j (fun x : Plane => x.2) = fun _ => if j = 1 then 1 else 0 := by
      funext x; exact pd_snd j x
    rw [ddc, c3, this, pd_const]
  match μ with
  | 0 =>
    rw [(ddc_lin hf c0 0 0).2, (ddc_lin hf c0 0 1).2, (ddc_lin hf c0 1 1).2, (ddc_lin hf c0 1 1).1,
      ite_eq_right (by decide)]
    linear_combination (1 / 2) * hu + (1 / 2) * hv
  | 1 =>
    rw [(ddc_lin hf c1 0 0).2, (ddc_lin hf c1 0 1).2, (ddc_lin hf c1 1 1).2, (ddc_lin hf c1 1 1).1,
      ite_eq_right (by decide)]
    linear_combination (-1 / 2) * hu + (1 / 2) * hv
  | 2 => rw [d2, d2, d2, c2, pd_fst, pd_fst]; simp
  | 3 => rw [d3, d3, d3, c3, pd_snd, pd_snd]; simp; ring

end Graph

/-- A graph of slope at most `1/10` (componentwise) has positive flat Gram determinant. -/
lemma fdet_gmap_pos {f : Plane → ℝ × ℝ} {s : Plane} (hf : ContDiffAt ℝ 2 f s)
    (h : ∀ a, |pd a (fu f) s| ≤ 1 / 10 ∧ |pd a (fv f) s| ≤ 1 / 10) : 0 < fdet (gmap f) s := by
  have m : ∀ a b, |pd a (fu f) s * pd b (fv f) s| ≤ 1 / 100 := fun a b => by
    rw [abs_mul]
    nlinarith [abs_nonneg (pd a (fu f) s), abs_nonneg (pd b (fv f) s), (h a).1, (h b).2]
  have c1 := abs_le.1 (m 0 0)
  have c2 := abs_le.1 (m 1 1)
  have c3 := abs_le.1 (m 0 1)
  have c4 := abs_le.1 (m 1 0)
  simp only [fdet, fgram_gmap hf, qq, ite_true, zero_ne_one, ite_false]
  nlinarith

/-- A `C²` graph of slope at most `1/10` that solves the graph equation is extremal. -/
theorem isExtremal_of_graphEq {f : Plane → ℝ × ℝ} (hf : ContDiffOn ℝ 2 f upper) (he : GraphEq f)
    (h : ∀ s ∈ upper, ∀ a, |pd a (fu f) s| ≤ 1 / 10 ∧ |pd a (fv f) s| ≤ 1 / 10) :
    IsExtremal (graphSurface f) := by
  intro n ψ hψ hc hs
  by_cases hn : n = 0
  swap
  · have : tsupport ψ = ∅ := by simpa [graphSurface, hn] using hs
    have : ψ = 0 := by
      funext s; exact image_eq_zero_of_notMem_tsupport (by simp [this])
    simp [this, hasDerivAt_const]
  have hs : tsupport ψ ⊆ upper := by simpa [graphSurface, hn] using hs
  have hA : ∀ s ∈ upper, ContDiffAt ℝ 2 f s := fun s h => hf.contDiffAt (isOpen_upper.mem_nhds h)
  have hd : ∀ s ∈ upper, 0 < fdet (gmap f) s := fun s hs => fdet_gmap_pos (hA s hs) (h s hs)
  have key := hasDerivAt_area_brk (φ := gmap f) isOpen_upper
    (fun s hs => (gmap_contDiffAt (hA s hs)).contDiffWithinAt)
    (fun s hs => by have h : 0 < s.2 := hs; simpa [gmap, ofUV] using h) hd hψ hc hs
  refine key.congr_deriv ?_
  have z : ∀ s, ∑ μ, sg μ * (brk (gmap f) μ s * ψ s μ) = 0 := fun s => by
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hsK : s ∈ tsupport ψ
    · have hu := hs hsK
      rw [brk_gmap (hA s hu) (hd s hu) hu (he s hu).1 (he s hu).2 μ]; ring
    · simp [image_eq_zero_of_notMem_tsupport hsK]
  simp [z]

/-- **Piece C.** -/
theorem pieceC : PieceC := by
  refine ⟨1 / 10, by norm_num, fun K hK e f hf => isExtremal_of_graphEq hf.smooth hf.eq ?_⟩
  exact fun s hs a => ⟨(hf.d1 s hs a).1.trans hK, (hf.d1 s hs a).2.trans hK⟩

end CleanHRT.Extremal

/-- **Piece C**: a small solution of the graph equation is an extremal graph. -/
theorem CleanHRT.pieceC : CleanHRT.PieceC := CleanHRT.Extremal.pieceC
