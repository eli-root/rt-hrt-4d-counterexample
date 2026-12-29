import CleanSecond.Flux
import CleanExist.Areas
import CleanHRT.Candidate

/-! Piece B3, part A: the area of a graph against the linear solution, pointwise. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace TiltAux
open Slope FluxAux

def RemX (x y : X) : ℝ := remainder (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)

lemma grad_pd {f : Plane → Plane} {s : Plane} (hf : DifferentiableAt ℝ f s) :
    grad f s = ![pd 0 (fu f) s, pd 0 (fv f) s, pd 1 (fu f) s, pd 1 (fv f) s] := by
  have a : fderiv ℝ (fu f) s = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f s) :=
    hf.hasFDerivAt.fst.fderiv
  have b : fderiv ℝ (fv f) s = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ f s) :=
    hf.hasFDerivAt.snd.fderiv
  unfold pd
  rw [a, b]
  rfl

lemma pd_sub {a b : Plane → ℝ} {s : Plane} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b s) (i) : pd i (fun s => a s - b s) s = pd i a s - pd i b s := by
  unfold pd; rw [fderiv_fun_sub ha hb]; rfl

/-- The area of `f` is that of `l`, minus two flux terms, minus a quadratic remainder. -/
lemma split {f l : Plane → Plane} {s : Plane} (hf : DifferentiableAt ℝ f s)
    (hl : DifferentiableAt ℝ l s) :
    area (grad f s)/s.2^2 = area (grad l s)/s.2^2
      - fluxTest (Jy (1,0) f) (Jz (1,0) f) (fun s => fu l s - fu f s) s
      - fluxTest (Jy (0,1) f) (Jz (0,1) f) (fun s => fv l s - fv f s) s
      - RemX (grad l s) (grad f s)/s.2^2/2 := by
  have fu' : DifferentiableAt ℝ (fu f) s := hf.fst
  have fv' : DifferentiableAt ℝ (fv f) s := hf.snd
  have lu' : DifferentiableAt ℝ (fu l) s := hl.fst
  have lv' : DifferentiableAt ℝ (fv l) s := hl.snd
  unfold fluxTest
  rw [pd_sub lu' fu', pd_sub lu' fu', pd_sub lv' fv', pd_sub lv' fv']
  have e0 : Jy (0,1) f s = -(flux (grad f s) 0/s.2^2)/2 := by
    have := (current_J (grad f s 0) (grad f s 1) (grad f s 2) (grad f s 3) s.2).1
    change -2 * Jy (0,1) f s = flux (grad f s) 0/s.2^2 at this
    linarith
  have e1 : Jy (1,0) f s = -(flux (grad f s) 1/s.2^2)/2 := by
    have := (current_J (grad f s 0) (grad f s 1) (grad f s 2) (grad f s 3) s.2).2
    change -2 * Jy (1,0) f s = flux (grad f s) 1/s.2^2 at this
    linarith
  have e2 : Jz (0,1) f s = -(flux (grad f s) 2/s.2^2)/2 := by
    have := (current_J (grad f s 2) (grad f s 3) (grad f s 0) (grad f s 1) s.2).1
    change -2 * Jz (0,1) f s = flux (grad f s) 2/s.2^2 at this
    linarith
  have e3 : Jz (1,0) f s = -(flux (grad f s) 3/s.2^2)/2 := by
    have := (current_J (grad f s 2) (grad f s 3) (grad f s 0) (grad f s 1) s.2).2
    change -2 * Jz (1,0) f s = flux (grad f s) 3/s.2^2 at this
    linarith
  have gf := grad_pd hf
  have gl := grad_pd hl
  have f0 : grad f s 0 = pd 0 (fu f) s := by rw [gf]; rfl
  have f1 : grad f s 1 = pd 0 (fv f) s := by rw [gf]; rfl
  have f2 : grad f s 2 = pd 1 (fu f) s := by rw [gf]; rfl
  have f3 : grad f s 3 = pd 1 (fv f) s := by rw [gf]; rfl
  have l0 : grad l s 0 = pd 0 (fu l) s := by rw [gl]; rfl
  have l1 : grad l s 1 = pd 0 (fv l) s := by rw [gl]; rfl
  have l2 : grad l s 2 = pd 1 (fu l) s := by rw [gl]; rfl
  have l3 : grad l s 3 = pd 1 (fv l) s := by rw [gl]; rfl
  rw [e0, e1, e2, e3, ← f0, ← f1, ← f2, ← f3, ← l0, ← l1, ← l2, ← l3]
  simp only [RemX, remainder, area, flux, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The first component of the flux is as small as the slopes of its row. -/
lemma J_small {a b c d V : ℝ} (x : Small a b c d) (ha : |a| ≤ V) (hc : |c| ≤ V) :
    |J a b c d| ≤ 2*V := by
  have g1 := x.G_bounds.1
  have V0 := (abs_nonneg _).trans ha
  have h1 : |cr a b c d| ≤ V/5 := by
    unfold cr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul ha x.hd (abs_nonneg _) V0, mul_le_mul hc x.hb (abs_nonneg _) V0]
  have h2 : |cr a b c d * c| ≤ V/5*(1/10) := by
    rw [abs_mul]; exact mul_le_mul h1 x.hc (abs_nonneg _) (by positivity)
  unfold J
  rw [abs_div, abs_of_pos (show 0 < G a b c d by linarith), div_le_iff₀ (by linarith)]
  have h3 : |a - cr a b c d * c/2| ≤ V + V/100 := by
    have := abs_le.mp ha
    have := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left g1 V0]

lemma flux_small {x : X} (hx : small x) {V : ℝ} :
    (|x 0| ≤ V → |x 2| ≤ V → |flux x 0| ≤ 2*V ∧ |flux x 2| ≤ 2*V) ∧
    (|x 1| ≤ V → |x 3| ≤ V → |flux x 1| ≤ 2*V ∧ |flux x 3| ≤ 2*V) :=
  ⟨fun a c => ⟨J_small hx a c, J_small hx.flip c a⟩,
    fun b d => ⟨J_small hx.row b d, J_small hx.flip.row d b⟩⟩

/-- The vertical flux needs only the two vertical slopes. -/
lemma J_vert {a b c d V : ℝ} (x : Small a b c d) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |J c d a b| ≤ 2*V := by
  have g1 := x.flip.G_bounds.1
  have V0 := (abs_nonneg _).trans hc
  have h1 : |cr c d a b| ≤ V/5 := by
    unfold cr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hc x.hb (abs_nonneg _) V0, mul_le_mul x.ha hd (abs_nonneg _) (by norm_num)]
  have h2 : |cr c d a b * a| ≤ V/5*(1/10) := by
    rw [abs_mul]; exact mul_le_mul h1 x.ha (abs_nonneg _) (by positivity)
  unfold J
  rw [abs_div, abs_of_pos (show 0 < G c d a b by linarith), div_le_iff₀ (by linarith)]
  have h3 : |c - cr c d a b * a/2| ≤ V + V/100 := by
    have := abs_le.mp hc
    have := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left g1 V0]

lemma flux_vert {x : X} (hx : small x) {V : ℝ} (h2 : |x 2| ≤ V) (h3 : |x 3| ≤ V) :
    |flux x 2| ≤ 2*V ∧ |flux x 3| ≤ 2*V :=
  ⟨J_vert hx h2 h3, J_vert hx.row h3 h2⟩

lemma RemX_bound {x y : X} (hx : small x) (hy : small y) {M : ℝ} (h : ∀ i, |x i - y i| ≤ M) :
    |RemX x y| ≤ 3*M^2 := remainder_bound hx hy (h 0) (h 1) (h 2) (h 3)

lemma J_cont {ι : Type*} [TopologicalSpace ι] {a b c d : ι → ℝ} {p : ι}
    (ha : ContinuousAt a p) (hb : ContinuousAt b p) (hc : ContinuousAt c p) (hd : ContinuousAt d p)
    (x : Small (a p) (b p) (c p) (d p)) : ContinuousAt (fun q => J (a q) (b q) (c q) (d q)) p := by
  have g : G (a p) (b p) (c p) (d p) ≠ 0 := by linarith [x.G_bounds.1]
  have n : ContinuousAt (fun q => a q - cr (a q) (b q) (c q) (d q) * c q / 2) p := by
    unfold cr; fun_prop
  have m : ContinuousAt (fun q => G (a q) (b q) (c q) (d q)) p := by unfold G cr; fun_prop
  exact n.div m g

lemma RemX_cont {x y : X} (hy : small y) : ContinuousAt (fun p : X × X => RemX p.1 p.2) (x,y) := by
  have a (i : Fin 4) : ContinuousAt (fun p : X × X => p.1 i) (x,y) := by fun_prop
  have b (i : Fin 4) : ContinuousAt (fun p : X × X => p.2 i) (x,y) := by fun_prop
  have G1 : ContinuousAt (fun p : X × X => 2*(G (p.1 0) (p.1 1) (p.1 2) (p.1 3) -
      G (p.2 0) (p.2 1) (p.2 2) (p.2 3))) (x,y) := by unfold G cr; fun_prop
  unfold RemX remainder
  exact (((G1.add ((J_cont (b 1) (b 0) (b 3) (b 2) hy.row).mul ((a 0).sub (b 0)))).add
    ((J_cont (b 0) (b 1) (b 2) (b 3) hy).mul ((a 1).sub (b 1)))).add
    ((J_cont (b 3) (b 2) (b 1) (b 0) hy.flip.row).mul ((a 2).sub (b 2)))).add
    ((J_cont (b 2) (b 3) (b 0) (b 1) hy.flip).mul ((a 3).sub (b 3)))

lemma area_cont : Continuous area := by unfold area G cr; fun_prop

lemma grad_cont {f : Plane → Plane} (hf : ContDiffOn ℝ 2 f upper) : ContinuousOn (grad f) upper := by
  have c (i) : ContinuousOn (col f i) upper :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_upper (by norm_num)).clm_apply continuousOn_const
  unfold grad
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (c 0).fst
  · exact (c 0).snd
  · exact (c 1).fst
  · exact (c 1).snd

lemma over_z {F : Plane → ℝ} (hF : ContinuousOn F upper) :
    ContinuousOn (fun s => F s/s.2^2) upper :=
  hF.div (continuous_snd.pow 2).continuousOn fun s hs => (pow_pos (show 0 < s.2 from hs) 2).ne'

/-- The cutoff area of a smooth graph is finite and is an integral over the box. -/
lemma area_box {f : Plane → Plane} (hf : ContDiffOn ℝ 2 f upper) {ε : ℝ} (h0 : 0 < ε) :
    (graphSurface f).area ε ≠ ⊤ ∧
    ((graphSurface f).area ε).toReal = ∫ s in generatorBox ε, area (grad f s)/s.2^2 := by
  have e : upper ∩ graphMap f ⁻¹' cutoffBox ε = generatorBox ε := by
    ext s
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨box_upper h0 h, h⟩
  have m : MeasurableSet (generatorBox ε) := (box_compact ε).measurableSet
  have d : ∀ s ∈ generatorBox ε, areaDensity (graphMap f) s = area (grad f s)/s.2^2 := fun s hs =>
    area_match ((hf.contDiffAt (isOpen_upper.mem_nhds (box_upper h0 hs))).differentiableAt (by norm_num))
      (box_upper h0 hs)
  have I : IntegrableOn (fun s => area (grad f s)/s.2^2) (generatorBox ε) :=
    box_integrable h0 (over_z (area_cont.comp_continuousOn (grad_cont hf)))
  have p : 0 ≤ᵐ[volume.restrict (generatorBox ε)] fun s => area (grad f s)/s.2^2 :=
    .of_forall fun s => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [area_graph, e, setLIntegral_congr_fun m fun s hs => by rw [d s hs]]
  refine ⟨I.lintegral_lt_top.ne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p I.aestronglyMeasurable]

end TiltAux
end CleanHRT
