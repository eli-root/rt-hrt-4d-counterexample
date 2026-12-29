import CleanHRT.TiltBounds
import CleanHRT.Generators
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Tilt
open Slope

variable {g : Fin 4 → ℝ → ℝ}

def V (h τ : ℝ) (u v : Plane) : X :=
  ![h*(τ*u.1-v.1),h*(τ*v.1-u.1),h*(τ*u.2-v.2),h*(τ*v.2-u.2)]

def atom (h τ : ℝ) (u : Fin 4 → Plane) (i : Fin 4) :=
  if i ∈ ({0,1} : Finset (Fin 4)) then V h τ (u i) 0 else V h τ 0 (u i)

def D (a : ℝ → ℝ) (s : Plane) : Plane := (pd 0 (ext a) s, pd 1 (ext a) s)

lemma D_cont {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) : Continuous (D a) := by
  have d := (ext_contDiff ha hc).continuous_fderiv (by norm_num)
  exact (d.clm_apply continuous_const).prodMk (d.clm_apply continuous_const)

lemma D_add {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b) (s : Plane) :
    D (fun y => a y+b y) s = D a s + D b s := by
  have e := funext (ext_add ha.continuous ca hb.continuous cb)
  unfold D pd
  rw [e,fderiv_fun_add ((ext_contDiff ha ca).differentiable (by norm_num) s)
    ((ext_contDiff hb cb).differentiable (by norm_num) s)]
  rfl

lemma D_zero (s : Plane) : D (fun _ => 0) s = 0 := by
  have e : ext (fun _ => 0) = fun _ => 0 := by funext s; simp [ext]
  simp [D,pd,e]

lemma split_data (hg : Teeth g) (I : Finset (Fin 4)) (s : Plane) :
    D (removed g I) s =
      (if 0 ∈ I then 0 else D (g 0) s) + (if 1 ∈ I then 0 else D (g 1) s) ∧
    D (added g I) s =
      (if 2 ∈ I then D (g 2) s else 0) + (if 3 ∈ I then D (g 3) s else 0) := by
  constructor
  · rw [funext (rem_eq g I)]
    by_cases u : (0:Fin 4) ∈ I <;> by_cases v : (1:Fin 4) ∈ I <;>
      simp [u,v,D_zero,D_add (hg.smooth 0) (hg.compact 0) (hg.smooth 1) (hg.compact 1)]
  rw [funext (add_eq g I)]
  by_cases u : (2:Fin 4) ∈ I <;> by_cases v : (3:Fin 4) ∈ I <;>
    simp [u,v,D_zero,D_add (hg.smooth 2) (hg.compact 2) (hg.smooth 3) (hg.compact 3)]

lemma VS (h τ : ℝ) (u v x y : Plane) :
    V h τ (u+v) (x+y) = V h τ u 0 + V h τ v 0 + V h τ 0 x + V h τ 0 y := by
  funext i
  fin_cases i <;> simp [V] <;> ring

lemma Vif (h τ : ℝ) (u : Plane) (b : Prop) [Decidable b] :
    V h τ (if b then 0 else u) 0 = (if b then 0 else V h τ u 0) ∧
    V h τ 0 (if b then u else 0) = (if b then V h τ 0 u else 0) := by
  have e : V h τ 0 0 = 0 := by funext i; fin_cases i <;> simp [V]
  split_ifs <;> simp [e]

lemma grad_linear (hg : Teeth g) (h τ : ℝ) (I : Finset (Fin 4)) (s : Plane) :
    grad (linear g h τ I) s = pick I (atom h τ (fun i => D (g i) s)) := by
  have e : grad (linear g h τ I) s = V h τ (D (removed g I) s) (D (added g I) s) := by
    have sm : ContDiff ℝ ∞ (removed g I) := by
      rw [funext (rem_eq g I)]
      have a := hg.smooth 0
      have b := hg.smooth 1
      split_ifs <;> fun_prop
    have cp : HasCompactSupport (removed g I) := by
      rw [funext (rem_eq g I)]
      split_ifs <;> try simp
      all_goals first | exact hg.compact _ | exact HasCompactSupport.zero | exact (hg.compact 0).add (hg.compact 1)
    have a := ((ext_contDiff sm cp).differentiable (by norm_num) s).hasFDerivAt
    have b := ((ext_contDiff (added_smooth hg I) (added_compact hg I)).differentiable (by norm_num) s).hasFDerivAt
    have t := (((a.const_mul τ).sub b).const_mul h).prodMk (((b.const_mul τ).sub a).const_mul h)
    simp only [Pi.sub_def] at t
    unfold grad col linear
    rw [t.fderiv]
    rfl
  rw [e,(split_data hg I s).1,(split_data hg I s).2,VS,
    (Vif h τ _ _).1,(Vif h τ _ _).1,(Vif h τ _ _).2,(Vif h τ _ _).2]
  simp [pick,atom]

lemma atom_bound {h τ B : ℝ} (hh : 0 ≤ h) (ht : τ ∈ Icc (0:ℝ) 1) (_hB : 0 ≤ B)
    (s : Plane) (i : Fin 4) (H : ∀ j, |pd j (ext (g i)) s| ≤ B) :
    ∀ j, |atom h τ (fun i => D (g i) s) i j| ≤ h*B := by
  intro j
  unfold atom
  split <;> fin_cases j <;> simp [V,D,abs_of_nonneg hh,abs_of_nonneg ht.1] <;>
    first | exact mul_le_mul_of_nonneg_left (H _) hh |
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (H _)) hh

/-- The signed sum is formed before integration. -/
def signed (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (s : Plane) :=
  Delta (fun I => area (grad (linear g h τ I) s)) / s.2^2

lemma signed_dom (hg : Teeth g) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ W, Integrable W ∧ ∀ τ ∈ Icc (0:ℝ) 1, ∀ s ∈ upper,
      |signed g h τ s| ≤ W s := by
  obtain ⟨B,hB,H⟩ := slope_bounds hg
  have t : Tendsto (fun h : ℝ => h*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun h : ℝ => h*B) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/40)),self_mem_nhdsWithin]
    with h e hh
  have h0 : 0 < h := hh
  refine ⟨_,decay_int.const_mul (10*h*B),fun τ ht s hs => ?_⟩
  obtain ⟨p,k,q⟩ := H s hs
  have d := decay_pos s
  have hz : 0 < s.2 := hs
  have t1 i j := (atom_bound h0.le ht hB s i (p i) j).trans (le_of_lt e)
  have t2 i hi := atom_bound h0.le ht (by positivity : 0 ≤ B*s.2^2*decay s) s i (q i hi)
  have bound := signed_bound _ k (by positivity) t1 t2
  unfold signed
  simp only [grad_linear hg,abs_div, abs_of_nonneg (sq_nonneg s.2)]
  refine (div_le_div_of_nonneg_right bound (sq_nonneg _)).trans_eq ?_
  field_simp
end Tilt
end CleanHRT
