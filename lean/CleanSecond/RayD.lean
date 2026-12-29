import CleanSecond.RayC

/-! Piece C, part D: the bounds for the graph `n`, moved from `s` to `p = Ψ s`. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray
variable {P Q T : Plane → ℝ} {h K : ℝ}

lemma Hyp.near_id (H : Hyp P Q T h K) {s : Plane} (hs : s ∈ upper) :
    s.2 ≤ 2 * (Psi Q T h s).2 ∧ rho (Psi Q T h s) ≤ 2 * rho s := by
  have hz : 0 < s.2 := hs
  have h1 := (H.psi_small hs).2.1
  have h2 := abs_le.1 ((norm_snd_le (psi Q T h s)).trans h1)
  have h3 := snd_le_rho s
  constructor
  · change s.2 ≤ 2 * (s.2 + (psi Q T h s).2)
    linarith [h2.1]
  · have h4 : ‖Psi Q T h s‖ ≤ ‖s‖ + ‖psi Q T h s‖ := norm_add_le _ _
    unfold rho at *
    linarith [norm_nonneg s]

lemma weight {z z' r r' : ℝ} (hz : 0 ≤ z) (hr : 0 < r) (hr' : 0 < r') (h1 : z ≤ 2 * z')
    (h2 : r' ≤ 2 * r) {a b : ℕ} (hab : a + b ≤ 7) : z ^ a / r ^ b ≤ 128 * (z' ^ a / r' ^ b) := by
  have hz' : 0 ≤ z' := by linarith
  have k1 : z ^ a ≤ 2 ^ a * z' ^ a := by rw [← mul_pow]; gcongr
  have k2 : r' ^ b ≤ 2 ^ b * r ^ b := by rw [← mul_pow]; gcongr
  have k3 : (2:ℝ) ^ a * 2 ^ b ≤ 128 := by
    rw [← pow_add]
    calc (2:ℝ) ^ (a + b) ≤ 2 ^ 7 := by gcongr; norm_num
      _ = 128 := by norm_num
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc z ^ a * r' ^ b ≤ (2 ^ a * z' ^ a) * (2 ^ b * r ^ b) := by gcongr
    _ = (2 ^ a * 2 ^ b) * (z' ^ a * r ^ b) := by ring
    _ ≤ 128 * (z' ^ a * r ^ b) := by gcongr
    _ = _ := by ring

/-- The first-order solution at zero tilt. -/
def lu (Q : Plane → ℝ) (h : ℝ) (s : Plane) : ℝ := -h * Q s

lemma pd_lu {Q : Plane → ℝ} (hQ : ContDiff ℝ 2 Q) (h : ℝ) (s : Plane) (i : Fin 2) :
    pd i (lu Q h) s = -h * pd i Q s := by
  have := ((hQ.differentiable (by norm_num) s).hasFDerivAt.const_mul (-h)).fderiv
  unfold pd
  rw [show fderiv ℝ (lu Q h) s = _ from this]
  rfl

lemma pd_comp_le {q : Plane → ℝ} {θ : Plane → Plane} {p : Plane} (hq : DifferentiableAt ℝ q (θ p))
    (hθ : DifferentiableAt ℝ θ p) (h2 : ‖fderiv ℝ θ p‖ ≤ 2) (i : Fin 2) :
    |pd i (fun p => q (θ p)) p| ≤ ‖fderiv ℝ q (θ p)‖ * 2 := by
  refine (pd_le i).trans ?_
  have : fderiv ℝ (fun p => q (θ p)) p = (fderiv ℝ q (θ p)).comp (fderiv ℝ θ p) := fderiv_comp p hq hθ
  rw [this]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

theorem Hyp.final (H : Hyp P Q T h K) {p : Plane} (hp : p ∈ upper) :
    |fu (nn Q T h) p - lu Q h p| ≤ 3072 * K ^ 9 * h ^ 3 * p.2 ^ 2 / rho p ^ 2 ∧
    (∀ i, |pd i (fu (nn Q T h)) p - pd i (lu Q h) p| ≤ 3072 * K ^ 9 * h ^ 3 * p.2 ^ 2 / rho p ^ 3) ∧
    (∀ i, |pd i (fv (nn Q T h)) p - pd i (lu P h) p| ≤ 3072 * K ^ 9 * h ^ 3 / rho p) ∧
    (∀ i j, |pd i (lu Q h) p * (pd j (fv (nn Q T h)) p - pd j (lu P h) p)|
      ≤ 3072 * K ^ 9 * h ^ 4 * p.2 ^ 2 / rho p ^ 3) ∧
    (∀ i, |pd i (lu Q h) p * (fv (nn Q T h) p - lu P h p)|
      ≤ 3072 * K ^ 9 * h ^ 4 * p.2 ^ 3 / rho p ^ 4) := by
  have hs := H.th_mem hp
  have hK0 := H.K0
  have hh := H.h0
  have hr := rhoS_pos p
  have hr' := rhoS_pos (th Q T h p)
  have hz : 0 < p.2 := hp
  have hz' : 0 < (th Q T h p).2 := hs
  obtain ⟨w1, w2⟩ := H.near_id hs
  obtain ⟨f1, f2, f3, f4, f5⟩ := H.five hs
  obtain ⟨⟨d1, d2⟩, -⟩ := H.q_gen hs le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  rw [H.Psi_th hp] at w1 w2 f4 f5
  have W {a b : ℕ} (hab : a + b ≤ 7) := weight (a := a) (b := b) hz'.le hr' hr w1 w2 hab
  have dθ := (H.th_cd hp).differentiableAt one_ne_zero
  have bθ := H.th_fd hp
  -- the differences are `qu ∘ θ`, `qv ∘ θ`
  have eu : ∀ x ∈ upper, fu (nn Q T h) x - lu Q h x = qu Q T h (th Q T h x) := fun x hx => by
    unfold qu; rw [H.Psi_th hx]; unfold fu nn lu; ring
  have ev : ∀ x ∈ upper, fv (nn Q T h) x - lu P h x = qv P Q T h (th Q T h x) := fun x hx => by
    unfold qv; rw [H.Psi_th hx]; unfold fv nn lu; ring
  have dn : DifferentiableAt ℝ (nn Q T h) p := (H.nn_cd hp).differentiableAt one_ne_zero
  have dlQ : DifferentiableAt ℝ (lu Q h) p := (H.Q2.differentiable (by norm_num) p).const_mul (-h)
  have dlP : DifferentiableAt ℝ (lu P h) p := (H.P2.differentiable (by norm_num) p).const_mul (-h)
  have dfu : DifferentiableAt ℝ (fu (nn Q T h)) p := dn.fst
  have dfv : DifferentiableAt ℝ (fv (nn Q T h)) p := dn.snd
  have pu (i) : |pd i (fu (nn Q T h)) p - pd i (lu Q h) p| ≤ ‖fderiv ℝ (qu Q T h) (th Q T h p)‖ * 2 := by
    refine le_trans (le_of_eq ?_) (pd_comp_le d1 dθ bθ i)
    have e : (fun x => fu (nn Q T h) x - lu Q h x) =ᶠ[𝓝 p] fun x => qu Q T h (th Q T h x) := by
      filter_upwards [isOpen_upper.mem_nhds hp] with x hx using eu x hx
    unfold pd
    rw [← e.fderiv_eq, fderiv_fun_sub dfu dlQ]; rfl
  have pv (i) : |pd i (fv (nn Q T h)) p - pd i (lu P h) p| ≤ ‖fderiv ℝ (qv P Q T h) (th Q T h p)‖ * 2 := by
    refine le_trans (le_of_eq ?_) (pd_comp_le d2 dθ bθ i)
    have e : (fun x => fv (nn Q T h) x - lu P h x) =ᶠ[𝓝 p] fun x => qv P Q T h (th Q T h x) := by
      filter_upwards [isOpen_upper.mem_nhds hp] with x hx using ev x hx
    unfold pd
    rw [← e.fderiv_eq, fderiv_fun_sub dfv dlP]; rfl
  have pl (i) : |pd i (lu Q h) p| ≤ h * ‖fderiv ℝ Q p‖ := by
    rw [pd_lu H.Q2, abs_mul, abs_neg, abs_of_pos hh]
    gcongr; exact pd_le i
  have M0 : 0 ≤ 12 * K ^ 9 * h ^ 3 := by positivity
  have f4' := f4.trans (mul_le_mul_of_nonneg_left (W (by norm_num)) M0)
  have f5' := f5.trans (mul_le_mul_of_nonneg_left (W (by norm_num)) M0)
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [eu p hp]
    calc _ ≤ 12 * K ^ 9 * h ^ 3 * (128 * (p.2 ^ 2 / rho p ^ 2)) := f1.trans (by gcongr; exact W (by norm_num))
      _ = 1536 * K ^ 9 * h ^ 3 * p.2 ^ 2 / rho p ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · refine (pu i).trans ?_
    calc _ ≤ 12 * K ^ 9 * h ^ 3 * (128 * (p.2 ^ 2 / rho p ^ 3)) * 2 := by
          gcongr; exact f2.trans (by gcongr; exact W (by norm_num))
      _ = _ := by ring
  · refine (pv i).trans ?_
    have := W (a := 0) (b := 1) (by norm_num)
    simp only [pow_zero, pow_one] at this
    calc _ ≤ 12 * K ^ 9 * h ^ 3 * (128 * (1 / rho p)) * 2 := by
          gcongr; exact f3.trans (by gcongr)
      _ = _ := by ring
  · rw [abs_mul]
    calc _ ≤ h * ‖fderiv ℝ Q p‖ * (‖fderiv ℝ (qv P Q T h) (th Q T h p)‖ * 2) := by
          gcongr
          · exact pl i
          · exact pv j
      _ = h * (‖fderiv ℝ Q p‖ * ‖fderiv ℝ (qv P Q T h) (th Q T h p)‖) * 2 := by ring
      _ ≤ h * (12 * K ^ 9 * h ^ 3 * (128 * (p.2 ^ 2 / rho p ^ 3))) * 2 := by
          gcongr
      _ = _ := by ring
  · rw [abs_mul, ev p hp]
    calc _ ≤ h * ‖fderiv ℝ Q p‖ * |qv P Q T h (th Q T h p)| := by
          gcongr; exact pl i
      _ = h * (‖fderiv ℝ Q p‖ * |qv P Q T h (th Q T h p)|) := by ring
      _ ≤ h * (12 * K ^ 9 * h ^ 3 * (128 * (p.2 ^ 3 / rho p ^ 4))) := by
          gcongr
      _ = 1536 * K ^ 9 * h ^ 4 * p.2 ^ 3 / rho p ^ 4 := by ring
      _ ≤ _ := by gcongr; norm_num

end Ray
end CleanHRT
