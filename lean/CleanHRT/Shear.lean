import CleanHRT.Graphs

/-!
# Eq. (5), the null normal, Raychaudhuri's equation in exact form, and eq. (9)

`f` is the graph `u = f, v = 0`. The notes use `f = -hΦ`.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT

/-! ### The null normal and the extrinsic curvature -/

/-- Christoffel term of the metric `z⁻² η`: `Γ(a, b) = -(a³ b + b³ a - η(a,b) ∂_z)/z`. This is the
standard formula, entered by hand; it is not derived from the metric in Lean. -/
def christoffel (p a b : Bulk) : Bulk := fun μ =>
  -(a 3 * b μ + b 3 * a μ - mink a b * (if μ = 3 then 1 else 0)) / p 3

/-- The null normal `k`, `k^v = 1`, in terms of `f_y, f_z`. -/
def nullNormal (fy fz : ℝ) : Bulk := ofUV ((fy ^ 2 + fz ^ 2) / 4) 1 (fy / 2) (fz / 2)

/-- `k` is null and orthogonal to both tangent vectors of the graph. -/
theorem nullNormal_spec (fy fz : ℝ) :
    mink (nullNormal fy fz) (nullNormal fy fz) = 0 ∧
    mink (nullNormal fy fz) (ofUV fy 0 1 0) = 0 ∧
    mink (nullNormal fy fz) (ofUV fz 0 0 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [nullNormal, mink_ofUV] <;> ring

/-- **Eq. (5)**: `g(∇_a k, e_b) = z⁻² · ½ (∂_a∂_b f - δ_ab z⁻¹ ∂_z f)`. Here `ka` is the coordinate
derivative of `k` in the direction `e_a`, and `(ey, ez)`, `(ey', ez')` are the `(y, z)` parts of the
two tangent vectors. It is an algebraic identity in the derivatives of `f`. The main theorem does not
use it: there the shear enters only through `areaDensity_nullDeform`. -/
theorem extrinsicCurvature (p : Bulk) (hp : 0 < p 3) (fy fz fay faz : ℝ) (ey ez ey' ez' : ℝ) :
    adsInner p
      (ofUV ((2 * fy * fay + 2 * fz * faz) / 4) 0 (fay / 2) (faz / 2)
        + christoffel p (ofUV (fy * ey + fz * ez) 0 ey ez) (nullNormal fy fz))
      (ofUV (fy * ey' + fz * ez') 0 ey' ez')
      = ((fay * ey' + faz * ez') - fz / p 3 * (ey * ey' + ez * ez')) / 2 / p 3 ^ 2 := by
  simp only [adsInner, mink, christoffel, nullNormal, ofUV, Pi.add_apply]
  simp
  field_simp
  ring

/-- The trace of the shear is half the operator of eq. (4). That a graph with zero trace is extremal
is `isExtremal_null`; the converse is not proved here. -/
theorem shear_trace (f : Plane → ℝ) (s : Plane) :
    (shear f s).trace = (pd 0 (pd 0 f) s + pd 1 (pd 1 f) s - 2 * pd 1 f s / s.2) / 2 := by
  simp [shear, Matrix.trace, Fin.sum_univ_two]; ring

/-! ### Area element along the null generators -/

/-- Partial derivatives commute for a `C²` function. -/
lemma pd_comm {f : Plane → ℝ} {s : Plane} (hf : ContDiffAt ℝ 2 f s) :
    pd 0 (pd 1 f) s = pd 1 (pd 0 f) s := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) s :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hf.isSymmSndFDerivAt (by simp)).eq (pbasis 0) (pbasis 1)
  have e : ∀ i j, pd i (pd j f) s = fderiv ℝ (fderiv ℝ f) s (pbasis i) (pbasis j) := fun i j => by
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]; exact h

lemma pd_differentiable {f : Plane → ℝ} {s : Plane} (hf : ContDiffAt ℝ 2 f s) (i : Fin 2) :
    DifferentiableAt ℝ (pd i f) s := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) s :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hd.clm_apply (differentiableAt_const _)

/-- The algebra behind the null area element: for the displaced point, the Gram determinant is
`det(1 + λσ)² / z⁴`, whatever the derivatives `l1, l2` of `λ` are. -/
lemma null_gram_identity (z b c l f1 f2 a11 a12 a22 c1 c2 : ℝ) (hz : z ≠ 0) (hw : 1 - b * l ≠ 0)
    (hb : b = f2 / (2 * z)) (hc : c = l / (1 - b * l)) :
    let U1 := f1 + c1 * ((f1 ^ 2 + f2 ^ 2) / 4) + c * ((f1 * a11 + f2 * a12) / 2)
    let U2 := f2 + c2 * ((f1 ^ 2 + f2 ^ 2) / 4) + c * ((f1 * a12 + f2 * a22) / 2)
    let Y1 := 1 + c1 * (f1 / 2) + c * (a11 / 2)
    let Y2 := c2 * (f1 / 2) + c * (a12 / 2)
    let Z1 := c1 * (f2 / 2) + c * (a12 / 2)
    let Z2 := 1 + c2 * (f2 / 2) + c * (a22 / 2)
    let Zn := z + c * (f2 / 2)
    let G11 := (-(U1 * c1 + c1 * U1) / 2 + Y1 * Y1 + Z1 * Z1) / Zn ^ 2
    let G22 := (-(U2 * c2 + c2 * U2) / 2 + Y2 * Y2 + Z2 * Z2) / Zn ^ 2
    let G12 := (-(U1 * c2 + c1 * U2) / 2 + Y1 * Y2 + Z1 * Z2) / Zn ^ 2
    let s11 := (a11 - f2 / z) / 2
    let s22 := (a22 - f2 / z) / 2
    G11 * G22 - G12 ^ 2
      = (((1 + l * s11) * (1 + l * s22) - l ^ 2 * (a12 / 2) ^ 2) / z ^ 2) ^ 2 := by
  intro U1 U2 Y1 Y2 Z1 Z2 Zn G11 G22 G12 s11 s22
  have hcw : c * (1 - b * l) = l := by rw [hc, div_mul_cancel₀ _ hw]
  have hf : f2 = 2 * z * b := by rw [hb]; field_simp
  have hZ : Zn = z / (1 - b * l) := by
    rw [eq_div_iff hw]; simp only [Zn]; rw [hf]; linear_combination (z * b) * hcw
  have hG : G11 * G22 - G12 ^ 2
      = (((1 + c * (a11 / 2)) * (1 + c * (a22 / 2)) - (c * (a12 / 2)) ^ 2) / Zn ^ 2) ^ 2 := by
    have hZn : Zn ≠ 0 := by rw [hZ]; exact div_ne_zero hz hw
    simp only [G11, G22, G12]
    rw [div_mul_div_comm, div_pow, div_pow, ← pow_add, ← pow_mul, ← sub_div]
    congr 1
    simp only [U1, U2, Y1, Y2, Z1, Z2]
    ring
  have hf2 : f2 / z = 2 * b := by rw [hb]; field_simp
  have e1 : 1 + c * (a11 / 2) = (1 + l * s11) / (1 - b * l) := by
    rw [eq_div_iff hw]; simp only [s11, hf2]; linear_combination (a11 / 2) * hcw
  have e2 : 1 + c * (a22 / 2) = (1 + l * s22) / (1 - b * l) := by
    rw [eq_div_iff hw]; simp only [s22, hf2]; linear_combination (a22 / 2) * hcw
  have e3 : c * (a12 / 2) = l * (a12 / 2) / (1 - b * l) := by
    rw [eq_div_iff hw]; linear_combination (a12 / 2) * hcw
  rw [hG, hZ, e1, e2, e3]
  congr 1
  rw [div_mul_div_comm, div_pow, div_pow, ← pow_two, ← sub_div,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hw), mul_pow]

lemma ofUV_hasFDerivAt4 {u v y z : Plane → ℝ} {s : Plane} (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s)
    (w : Plane) :
    fderiv ℝ (fun s => ofUV (u s) (v s) (y s) (z s)) s w
      = ofUV (fderiv ℝ u s w) (fderiv ℝ v s w) (fderiv ℝ y s w) (fderiv ℝ z s w) := by
  have key : HasFDerivAt (fun s => ofUV (u s) (v s) (y s) (z s))
      (ContinuousLinearMap.pi ![(1 / 2 : ℝ) • (fderiv ℝ u s + fderiv ℝ v s),
        (1 / 2 : ℝ) • (fderiv ℝ v s - fderiv ℝ u s), fderiv ℝ y s, fderiv ℝ z s]) s := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine ((hu.hasFDerivAt.add hv.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun x => ?_) |>.congr_fderiv ?_
      · simp [ofUV]; ring
      · ext <;> simp
    · refine ((hv.hasFDerivAt.sub hu.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun x => ?_) |>.congr_fderiv ?_
      · simp [ofUV]; ring
      · ext <;> simp
    · exact hy.hasFDerivAt
    · exact hz.hasFDerivAt
  rw [key.fderiv]
  ext i
  fin_cases i <;> simp [ofUV] <;> ring

/-- **Area element of the null deformation, exact form.** For any `C²` graph `u = f, v = 0` and any
differentiable affine distance `λ(y, z)`, the surface `N(λ)` has area element
`|det(1 + λσ)| z⁻²`. The derivatives of `λ` drop out (footnote 4 of the notes). -/
theorem areaDensity_nullDeform {f lam : Plane → ℝ} {s : Plane} (hf : ContDiffAt ℝ 2 f s)
    (hl : DifferentiableAt ℝ lam s) (hs : 0 < s.2)
    (hw : 1 - pd 1 f s / (2 * s.2) * lam s ≠ 0) :
    areaDensity (fun s => nullPoint f (lam s) s) s
      = |(1 + lam s • shear f s).det| / s.2 ^ 2 := by
  have hf0 : DifferentiableAt ℝ f s := hf.differentiableAt (by norm_num)
  have h0 := pd_differentiable hf 0
  have h1 := pd_differentiable hf 1
  have hsnd : DifferentiableAt ℝ (fun s : Plane => s.2) s := differentiableAt_snd
  have hfst : DifferentiableAt ℝ (fun s : Plane => s.1) s := differentiableAt_fst
  set c : Plane → ℝ := fun s => lam s / (1 - pd 1 f s / (2 * s.2) * lam s) with hcdef
  have hc : DifferentiableAt ℝ c s := by
    have hne : 2 * s.2 ≠ 0 := mul_ne_zero two_ne_zero hs.ne'
    have h2 : DifferentiableAt ℝ (fun s : Plane => pd 1 f s / (2 * s.2)) s := by
      simp only [div_eq_mul_inv]
      exact h1.fun_mul ((hsnd.const_mul 2).fun_inv hne)
    have h3 : DifferentiableAt ℝ (fun s : Plane => 1 - pd 1 f s / (2 * s.2) * lam s) s :=
      (differentiableAt_const 1).fun_sub (h2.fun_mul hl)
    rw [hcdef]
    simp only [div_eq_mul_inv] at h3 hw ⊢
    exact hl.fun_mul (h3.fun_inv hw)
  have hU : DifferentiableAt ℝ (fun s => f s + c s * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)) s := by
    fun_prop
  have hY : DifferentiableAt ℝ (fun s : Plane => s.1 + c s * (pd 0 f s / 2)) s := by fun_prop
  have hZ : DifferentiableAt ℝ (fun s : Plane => s.2 + c s * (pd 1 f s / 2)) s := by fun_prop
  have hfun : (fun s => nullPoint f (lam s) s) = fun s =>
      ofUV (f s + c s * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)) (c s)
        (s.1 + c s * (pd 0 f s / 2)) (s.2 + c s * (pd 1 f s / 2)) := rfl
  have dU : ∀ w, fderiv ℝ (fun s => f s + c s * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)) s w
      = fderiv ℝ f s w + fderiv ℝ c s w * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)
        + c s * ((pd 0 f s * fderiv ℝ (pd 0 f) s w + pd 1 f s * fderiv ℝ (pd 1 f) s w) / 2) := by
    intro w
    have := hf0.hasFDerivAt.add (hc.hasFDerivAt.mul
      (((h0.hasFDerivAt.pow 2).add (h1.hasFDerivAt.pow 2)).mul_const (4⁻¹ : ℝ)))
    have e := this.fderiv
    simp only [div_eq_mul_inv] at e ⊢
    erw [e]
    simp
    ring
  have dY : ∀ w : Plane, fderiv ℝ (fun s : Plane => s.1 + c s * (pd 0 f s / 2)) s w
      = w.1 + fderiv ℝ c s w * (pd 0 f s / 2) + c s * (fderiv ℝ (pd 0 f) s w / 2) := by
    intro w
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := s)).add
      (hc.hasFDerivAt.mul (h0.hasFDerivAt.mul_const (2⁻¹ : ℝ)))
    have e := this.fderiv
    simp only [div_eq_mul_inv] at e ⊢
    erw [e]
    simp
    ring
  have dZ : ∀ w : Plane, fderiv ℝ (fun s : Plane => s.2 + c s * (pd 1 f s / 2)) s w
      = w.2 + fderiv ℝ c s w * (pd 1 f s / 2) + c s * (fderiv ℝ (pd 1 f) s w / 2) := by
    intro w
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := s)).add
      (hc.hasFDerivAt.mul (h1.hasFDerivAt.mul_const (2⁻¹ : ℝ)))
    have e := this.fderiv
    simp only [div_eq_mul_inv] at e ⊢
    erw [e]
    simp
    ring
  have hG : ∀ i j, gram (fun s => nullPoint f (lam s) s) s i j = adsInner
      (nullPoint f (lam s) s)
      (ofUV (fderiv ℝ f s (pbasis i) + fderiv ℝ c s (pbasis i) * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)
        + c s * ((pd 0 f s * fderiv ℝ (pd 0 f) s (pbasis i)
          + pd 1 f s * fderiv ℝ (pd 1 f) s (pbasis i)) / 2)) (fderiv ℝ c s (pbasis i))
        ((pbasis i).1 + fderiv ℝ c s (pbasis i) * (pd 0 f s / 2)
          + c s * (fderiv ℝ (pd 0 f) s (pbasis i) / 2))
        ((pbasis i).2 + fderiv ℝ c s (pbasis i) * (pd 1 f s / 2)
          + c s * (fderiv ℝ (pd 1 f) s (pbasis i) / 2)))
      (ofUV (fderiv ℝ f s (pbasis j) + fderiv ℝ c s (pbasis j) * ((pd 0 f s ^ 2 + pd 1 f s ^ 2) / 4)
        + c s * ((pd 0 f s * fderiv ℝ (pd 0 f) s (pbasis j)
          + pd 1 f s * fderiv ℝ (pd 1 f) s (pbasis j)) / 2)) (fderiv ℝ c s (pbasis j))
        ((pbasis j).1 + fderiv ℝ c s (pbasis j) * (pd 0 f s / 2)
          + c s * (fderiv ℝ (pd 0 f) s (pbasis j) / 2))
        ((pbasis j).2 + fderiv ℝ c s (pbasis j) * (pd 1 f s / 2)
          + c s * (fderiv ℝ (pd 1 f) s (pbasis j) / 2))) := by
    intro i j
    rw [gram, hfun, ofUV_hasFDerivAt4 hU hc hY hZ, ofUV_hasFDerivAt4 hU hc hY hZ]
    simp only [dU, dY, dZ]
  have hsym : fderiv ℝ (pd 0 f) s (pbasis 1) = fderiv ℝ (pd 1 f) s (pbasis 0) := (pd_comm hf).symm
  have key := null_gram_identity s.2 (pd 1 f s / (2 * s.2)) (c s) (lam s) (pd 0 f s) (pd 1 f s)
    (fderiv ℝ (pd 0 f) s (pbasis 0)) (fderiv ℝ (pd 1 f) s (pbasis 0))
    (fderiv ℝ (pd 1 f) s (pbasis 1)) (fderiv ℝ c s (pbasis 0)) (fderiv ℝ c s (pbasis 1))
    hs.ne' hw rfl rfl
  simp only at key
  have hdet : (1 + lam s • shear f s).det =
      (1 + lam s * ((fderiv ℝ (pd 0 f) s (pbasis 0) - pd 1 f s / s.2) / 2))
        * (1 + lam s * ((fderiv ℝ (pd 1 f) s (pbasis 1) - pd 1 f s / s.2) / 2))
        - lam s ^ 2 * (fderiv ℝ (pd 1 f) s (pbasis 0) / 2) ^ 2 := by
    have e01 : pd 0 (pd 1 f) s = fderiv ℝ (pd 1 f) s (pbasis 0) := rfl
    have e10 : pd 1 (pd 0 f) s = fderiv ℝ (pd 1 f) s (pbasis 0) := hsym
    have e00 : pd 0 (pd 0 f) s = fderiv ℝ (pd 0 f) s (pbasis 0) := rfl
    have e11 : pd 1 (pd 1 f) s = fderiv ℝ (pd 1 f) s (pbasis 1) := rfl
    rw [Matrix.det_fin_two]
    simp [shear, e01, e10, e00, e11]
    ring
  rw [areaDensity, hdet, ← abs_of_pos (show (0:ℝ) < s.2 ^ 2 by positivity), ← abs_div,
    ← Real.sqrt_sq_eq_abs, ← key, hG, hG, hG]
  congr 1
  have p0 : ∀ g : Plane → ℝ, fderiv ℝ g s (pbasis 0) = pd 0 g s := fun _ => rfl
  have p1 : ∀ g : Plane → ℝ, fderiv ℝ g s (pbasis 1) = pd 1 g s := fun _ => rfl
  have hsym' : pd 1 (pd 0 f) s = pd 0 (pd 1 f) s := (pd_comm hf).symm
  have hz3 : nullPoint f (lam s) s 3 = s.2 + c s * (pd 1 f s / 2) := by simp [nullPoint, ofUV, c]
  have b0 : pbasis 0 = ((1:ℝ), (0:ℝ)) := rfl
  have b1 : pbasis 1 = ((0:ℝ), (1:ℝ)) := rfl
  simp only [adsInner, mink_ofUV, hz3, p0, p1, hsym']
  simp only [b0, b1, zero_add]

/-- With the extremal equation, `det(1 + λσ) = 1 - ½ λ² |σ|²` exactly: Raychaudhuri's equation
integrated along a generator of empty AdS4, with no higher-order term. -/
theorem det_one_add_shear {f : Plane → ℝ} {s : Plane} (hf : ContDiffAt ℝ 2 f s)
    (h4 : (shear f s).trace = 0) (l : ℝ) :
    (1 + l • shear f s).det = 1 - l ^ 2 * shearSq f s / 2 := by
  have hsym : shear f s 1 0 = shear f s 0 1 := by simp [shear, pd_comm hf]
  have ht : shear f s 1 1 = -shear f s 0 0 := by
    rw [Matrix.trace_fin_two] at h4; linarith
  rw [Matrix.det_fin_two, shearSq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  simp [Fin.sum_univ_two, hsym, ht]
  ring

/-- **Eq. (9), exact**: `a(λ₁) + a(λ₂) - a(λ₁ + λ₂) - a(0) = λ₁ λ₂ |σ|²`. The error term `O(h³)` in
the notes is in fact zero in empty AdS4. -/
theorem mixed_difference {f : Plane → ℝ} {s : Plane} (hf : ContDiffAt ℝ 2 f s)
    (h4 : (shear f s).trace = 0) (l₁ l₂ : ℝ) :
    (1 + l₁ • shear f s).det + (1 + l₂ • shear f s).det - (1 + (l₁ + l₂) • shear f s).det
      - (1 + (0:ℝ) • shear f s).det = l₁ * l₂ * shearSq f s := by
  rw [det_one_add_shear hf h4, det_one_add_shear hf h4, det_one_add_shear hf h4,
    det_one_add_shear hf h4]
  ring

end CleanHRT
