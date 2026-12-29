import CleanHRT.Coercivity

/-! A local-to-integral reduction for the energy and area estimates.
The comparison flux may be modified by divergence-free corrections. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT
namespace Slope
abbrev X := Fin 4 → ℝ

def grad (f : Plane → Plane) (s : Plane) : X :=
  ![(col f 0 s).1,(col f 0 s).2,(col f 1 s).1,(col f 1 s).2]

def small (x : X) := Small (x 0) (x 1) (x 2) (x 3)
def flux (x : X) : X := ![J (x 0) (x 1) (x 2) (x 3),J (x 1) (x 0) (x 3) (x 2),
  J (x 2) (x 3) (x 0) (x 1),J (x 3) (x 2) (x 1) (x 0)]
def area (x : X) := G (x 0) (x 1) (x 2) (x 3)
def dot (x y : X) := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3
def swap (x : X) : X := ![x 1,x 0,x 3,x 2]
def en (x : X) := dot x x

lemma grad_small {f : Plane → Plane} {s : Plane} (h : ‖fderiv ℝ f s‖ ≤ 1/10) :
    small (grad f s) := by
  have H (i) : |(col f i s).1| ≤ 1/10 ∧ |(col f i s).2| ≤ 1/10 := by
    have h1 : ‖col f i s‖ ≤ 1/10 := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [show ‖pbasis i‖ = 1 by fin_cases i <;> simp [pbasis, Prod.norm_def], mul_one]
      exact h
    simpa [Prod.norm_def] using h1
  exact ⟨(H 0).1,(H 0).2,(H 1).1,(H 1).2⟩

lemma area_match {f : Plane → Plane} {s : Plane} (hf : DifferentiableAt ℝ f s) (hs : s ∈ upper) :
    areaDensity ((graphSurface f).φ 0) s = area (grad f s) / s.2^2 :=
  areaDensity_graph hf hs

lemma energy_pos (x : X) : 0 ≤ en x := by
  unfold en dot
  simp only [← sq]; positivity

private lemma young (r w : X) :
    |dot r w| ≤ en w/10 + 3*en r := by
  have e (a b : ℝ) : |a*b| ≤ b*b/10+3*(a*a) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b+5*a),sq_nonneg (b-5*a)]
  unfold en dot
  refine (abs_add_le _ _).trans ?_
  have h := abs_add_le (r 0*w 0+r 1*w 1) (r 2*w 2)
  linarith only [h,abs_add_le (r 0*w 0) (r 1*w 1),e (r 0) (w 0),e (r 1) (w 1),
    e (r 2) (w 2),e (r 3) (w 3)]

/-- The two errors are controlled at once. k is the reference flux, not necessarily flux y. -/
theorem pointwise {x y : X} (hx : small x) (hy : small y) (k : X) :
    en (x-y)/2 ≤ dot (flux x-k) (x-y) + 3*en (flux y-k) ∧
    |2*(area x-area y)+dot (swap k) (x-y)| ≤ 13*en (x-y)+3*en (flux y-k) := by
  have H := energy_area hx hy
  have he : en (x-y) = (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2+(x 3-y 3)^2 := by
    simp [en,dot,sq]
  have ha : dot (flux x-k) (x-y) =
      pairing (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) + dot (flux y-k) (x-y) := by
    simp [dot,flux,pairing]
    ring
  have hb : 2*(area x-area y)+dot (swap k) (x-y) =
      remainder (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) - dot (swap (flux y-k)) (x-y) := by
    simp [dot,swap,area,remainder,flux]
    ring
  rw [← he] at H
  rw [ha,hb]
  constructor
  · linarith only [H.1,abs_le.mp (young (flux y-k) (x-y))]
  · have t := young (swap (flux y-k)) (x-y)
    rw [show en (swap (flux y-k)) = en (flux y-k) by simp [en,swap,dot]; ring] at t
    apply (abs_sub _ _).trans
    linarith only [t,H.2,energy_pos (x-y)]

def energy (f l : Plane → Plane) (s : Plane) := en (grad f s-grad l s)/s.2^2
def residual (l : Plane → Plane) (k : Plane → X) (s : Plane) := en (flux (grad l s)-k s)/s.2^2
def work (f l : Plane → Plane) (k : Plane → X) (s : Plane) :=
  dot (flux (grad f s)-k s) (grad f s-grad l s)/s.2^2
def first (f l : Plane → Plane) (k : Plane → X) (s : Plane) :=
  dot (swap (k s)) (grad f s-grad l s)/s.2^2
def gap (f l : Plane → Plane) (s : Plane) := (area (grad f s)-area (grad l s))/s.2^2

/-- Finite-domain estimate. No uniform bound on the tame-end constants is needed
if both work terms are sent to zero at each fixed height and tilt. -/
theorem comparison {f l : Plane → Plane} {k : Plane → X} {U : Set Plane}
    (hU : MeasurableSet U) (_hu : U ⊆ upper)
    (hf : ∀ s ∈ U, ‖fderiv ℝ f s‖ ≤ 1/10) (hl : ∀ s ∈ U, ‖fderiv ℝ l s‖ ≤ 1/10)
    (ie : IntegrableOn (energy f l) U) (ir : IntegrableOn (residual l k) U)
    (iw : IntegrableOn (work f l k) U) (it : IntegrableOn (first f l k) U)
    (ig : IntegrableOn (gap f l) U) :
    (∫ s in U, energy f l s) ≤ 2*(∫ s in U, work f l k s) + 6*(∫ s in U, residual l k s) ∧
    |2*(∫ s in U, gap f l s)+(∫ s in U, first f l k s)| ≤
      13*(∫ s in U, energy f l s)+3*(∫ s in U, residual l k s) := by
  have H (s) (hs : s ∈ U) := pointwise (grad_small (hf s hs)) (grad_small (hl s hs)) (k s)
  constructor
  · have e : (∫ s in U, energy f l s) ≤ ∫ s in U, (2*work f l k s + 6*residual l k s) := by
      refine integral_mono_ae ie ((iw.const_mul 2).add (ir.const_mul 6)) ?_
      filter_upwards [ae_restrict_mem hU] with s hs
      have t := div_le_div_of_nonneg_right (H s hs).1 (sq_nonneg s.2)
      dsimp [energy, work, residual]
      rw [add_div] at t
      simp only [div_eq_mul_inv] at t ⊢
      linarith only [t]
    rwa [integral_add (iw.const_mul 2) (ir.const_mul 6), integral_const_mul, integral_const_mul] at e
  · rw [← integral_const_mul, ← integral_add (ig.const_mul 2) it,
        ← integral_const_mul, ← integral_const_mul, ← integral_add (ie.const_mul 13) (ir.const_mul 3)]
    refine norm_integral_le_of_norm_le (f := fun s => 2*gap f l s + first f l k s) ((ie.const_mul 13).add (ir.const_mul 3)) ?_
    filter_upwards [ae_restrict_mem hU] with s hs
    dsimp [energy, gap, first, residual]
    rw [← mul_div_assoc, ← add_div, abs_div, abs_of_nonneg (sq_nonneg s.2),
      ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (H s hs).2 (sq_nonneg _)

/-- Stream function for correcting a horizontal boundary current b(y). -/
def stream (b : ℝ → ℝ) (s : Plane) := -b s.1 / (s.2*(1+s.2^2))

def correction (b : ℝ → ℝ) (s : Plane) : Plane :=
  (s.2^2 * pd 1 (stream b) s, -s.2^2 * pd 0 (stream b) s)

lemma correction_div {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (s : Plane) (hs : s ∈ upper) :
    fluxDiv (fun t => (correction b t).1 / t.2^2)
      (fun t => (correction b t).2 / t.2^2) s = 0 := by
  have hz : 0 < s.2 := hs
  have H : ContDiffAt ℝ 2 (stream b) s := by
    unfold stream
    fun_prop (disch := positivity)
  have e : (fun t => (correction b t).1/t.2^2) =ᶠ[𝓝 s] pd 1 (stream b) := by
    filter_upwards [isOpen_upper.mem_nhds hs] with t ht
    have h : 0 < t.2 := ht
    dsimp [correction]
    field_simp
  have e' : (fun t => (correction b t).2/t.2^2) =ᶠ[𝓝 s] fun t => -pd 0 (stream b) t := by
    filter_upwards [isOpen_upper.mem_nhds hs] with t ht
    have h : 0 < t.2 := ht
    dsimp [correction]
    field_simp
  unfold fluxDiv
  rw [pd, pd, e.fderiv_eq, e'.fderiv_eq,
    fderiv_fun_neg]
  exact sub_eq_zero.mpr (pd_comm H)

/-- Reference solution, as a pair in null coordinates. -/
def linear (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) (s : Plane) : Plane :=
  (h*(τ*ext (removed g I) s-ext (added g I) s),
   h*(τ*ext (added g I) s-ext (removed g I) s))

def corrected (l : Plane → Plane) (s : Plane) : X :=
  let b := fun y : ℝ => flux (grad l (y,0)) - grad l (y,0)
  let u := correction (fun y => b y 0) s
  let v := correction (fun y => b y 1) s
  grad l s + ![u.1,v.1,u.2,v.2]

end Slope
end CleanHRT
