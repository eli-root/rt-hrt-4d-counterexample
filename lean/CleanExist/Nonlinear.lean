import CleanExist.NonlinearJets

/-!
# From the linear solver to solutions of the graph equation
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Jets of the pair `(u, v)`. -/
abbrev YY := Fin 2 → Fin 6 → AA
/-- Sources of the pair `(u, v)`. -/
abbrev XX := Fin 2 → AA

/-- One jet as a linear map. -/
def pj (c : Fin 2) (j : Fin 6) : YY →L[ℂ] AA :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Fin 6 → AA) c)

/-- `q_ab` for `a, b ∈ {0, 1}` in the algebra. -/
def qA (a b : Fin 6) (x : YY) : AA :=
  (-(1 / 2 : ℝ) : ℂ) • (cv (x 0 a) (x 1 b) + cv (x 1 a) (x 0 b))

/-- The nonlinear part of the graph equation in the algebra, for the component `c`. -/
def PA (x : YY) (c : Fin 2) : AA :=
  cv (qA 1 1 x) (x c 2) - (2 : ℂ) • cv (qA 0 1 x) (x c 3) + cv (qA 0 0 x) (x c 4)
    - (2 : ℂ) • (cv (qA 0 0 x) (x c 5) + cv (qA 1 1 x) (x c 5)
      + (cv (qA 0 0 x) (cv (qA 1 1 x) (x c 5)) - cv (qA 0 1 x) (cv (qA 0 1 x) (x c 5))))

theorem o1_pj (c : Fin 2) (j : Fin 6) : O1 fun x : YY => x c j := O1.clm (pj c j)

theorem o2_qA (a b : Fin 6) : O2 (qA a b) :=
  ((O2.bilin cv (o1_pj 0 a) (o1_pj 1 b)).add (O2.bilin cv (o1_pj 1 a) (o1_pj 0 b))).smul _

theorem o2_PA : O2 PA := by
  refine O2.pi fun c => ?_
  have q := fun a b => (o2_qA a b).o1
  have t := fun a b j => O2.bilin cv (q a b) (o1_pj c j)
  exact (((t 1 1 2).sub ((t 0 1 3).smul 2)).add (t 0 0 4)).sub
    ((((t 0 0 5).add (t 1 1 5)).add ((O2.bilin cv (q 0 0) (t 1 1 5).o1).sub
      (O2.bilin cv (q 0 1) (t 0 1 5).o1))).smul 2)

theorem herm_qA {x : YY} (hx : ∀ c j, IsHerm (x c j)) (a b : Fin 6) : IsHerm (qA a b x) := by
  have := (((hx 0 a).cv (hx 1 b)).add ((hx 1 a).cv (hx 0 b))).smul (-(1 / 2))
  simpa [qA] using this

theorem herm_PA {x : YY} (hx : ∀ c j, IsHerm (x c j)) (c : Fin 2) : IsHerm (PA x c) := by
  have q := herm_qA hx
  have two : ∀ {a : AA}, IsHerm a → IsHerm ((2 : ℂ) • a) := fun ha => by simpa using ha.smul 2
  exact ((((q 1 1).cv (hx c 2)).sub (two ((q 0 1).cv (hx c 3)))).add ((q 0 0).cv (hx c 4))).sub
    (two ((((q 0 0).cv (hx c 5)).add ((q 1 1).cv (hx c 5))).add
      (((q 0 0).cv ((q 1 1).cv (hx c 5))).sub ((q 0 1).cv ((q 0 1).cv (hx c 5))))))

theorem lam_qA (a b : Fin 6) (x : YY) (s : Plane) : lam (qA a b x) s =
    -(lam (x 0 a) s * lam (x 1 b) s + lam (x 1 a) s * lam (x 0 b) s) / 2 := by
  rw [qA, lam_smul, lam_add, lam_cv, lam_cv]; push_cast; ring

theorem lam_PA (x : YY) (c : Fin 2) (s : Plane) : lam (PA x c) s =
    lam (qA 1 1 x) s * lam (x c 2) s - 2 * (lam (qA 0 1 x) s * lam (x c 3) s)
      + lam (qA 0 0 x) s * lam (x c 4) s
    - 2 * ((lam (qA 0 0 x) s + lam (qA 1 1 x) s
      + (lam (qA 0 0 x) s * lam (qA 1 1 x) s - lam (qA 0 1 x) s ^ 2)) * lam (x c 5) s) := by
  simp only [PA, lam_sub, lam_add, lam_smul, lam_cv]; ring

/-- The graph equation from the equation in the algebra. -/
theorem graphOp_zero {f : Plane → ℝ × ℝ} {x : YY} {T : XX} (hu : HJ (fu f) (x 0) (T 0))
    (hv : HJ (fv f) (x 1) (T 1)) {w : Plane → ℝ} {c : Fin 2} (hw : HJ w (x c) (T c))
    (hT : T c = -PA x c) {s : Plane} (hs : s ∈ upper) : graphOp f w s = 0 := by
  have q : ∀ a b : Fin 2, ∀ a' b' : Fin 6,
      lam (x 0 a') s = ((pd a (fu f) s : ℝ) : ℂ) → lam (x 1 a') s = ((pd a (fv f) s : ℝ) : ℂ) →
      lam (x 0 b') s = ((pd b (fu f) s : ℝ) : ℂ) → lam (x 1 b') s = ((pd b (fv f) s : ℝ) : ℂ) →
      lam (qA a' b' x) s = ((qq f a b s : ℝ) : ℂ) := by
    intro a b a' b' h1 h2 h3 h4
    rw [lam_qA, h1, h2, h3, h4, qq]; push_cast; ring
  have q00 := q 0 0 0 0 (hu.y s hs).symm (hv.y s hs).symm (hu.y s hs).symm (hv.y s hs).symm
  have q01 := q 0 1 0 1 (hu.y s hs).symm (hv.y s hs).symm (hu.z s hs).symm (hv.z s hs).symm
  have q11 := q 1 1 1 1 (hu.z s hs).symm (hv.z s hs).symm (hu.z s hs).symm (hv.z s hs).symm
  have h := congrArg (fun a => lam a s) (hw.src.trans hT)
  simp only [lam_neg, lam_PA, lam_sub, lam_add, lam_smul, q00, q01, q11, ← hw.yy s hs,
    ← hw.yz s hs, ← hw.zz s hs, ← hw.w s hs] at h
  have h' : (((1 + s.2) * graphOp f w s : ℝ) : ℂ) = 0 := by
    rw [graphOp]; push_cast at h ⊢; linear_combination h
  have h'' := (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h'))
  have hs' : 0 < s.2 := hs
  exact h''.resolve_left (by positivity)

/-- Bounds that follow from the jets. -/
theorem HJ.bounds {U : Plane → ℝ} {j : Fin 6 → AA} {G : AA} (hU : HJ U j G) {K : ℝ} (hK : ‖j‖ ≤ K)
    {s : Plane} (hs : s ∈ upper) : (∀ a, |pd a U s| ≤ K) ∧ |pd 1 U s| ≤ K * (s.2 / (1 + s.2)) ∧
      ∀ a b, |pd a (pd b U) s| ≤ K / (1 + s.2) := by
  have hs' : 0 < s.2 := hs
  have b : ∀ {r : ℝ} {i : Fin 6}, (r : ℂ) = lam (j i) s → |r| ≤ K := fun {r i} h => by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
    exact ((norm_lam_le _ _).trans (norm_le_pi_norm j i)).trans hK
  have b' : ∀ {r : ℝ} {i : Fin 6}, (((1 + s.2) * r : ℝ) : ℂ) = lam (j i) s → |r| ≤ K / (1 + s.2) :=
    fun {r i} h => by
      have := b h
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + s.2)] at this
      rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨fun a => ?_, ?_, fun a c => ?_⟩
  · fin_cases a
    · exact b (hU.y s hs)
    · exact b (hU.z s hs)
  · have := b' (hU.w s hs)
    rw [abs_div, abs_of_pos hs', div_le_iff₀ hs'] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  · fin_cases a <;> fin_cases c
    · exact b' (hU.yy s hs)
    · exact b' (hU.yz s hs)
    · exact b' (hU.zy s hs)
    · exact b' (hU.zz s hs)

theorem refE_trace (e : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) (he : ∀ y, |e y| ≤ K) {s : Plane}
    (hs : s ∈ upper) : |refE e s - e s.1| ≤ 2 * K * s.2 := by
  have hs' : 0 < s.2 := hs
  have h1 : refE e s - e s.1 = -(e s.1 * (1 - 1 / (1 + s.2 ^ 2) ^ 2)) := by rw [refE]; ring
  have h2 : 1 / (1 + s.2 ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg s.2, sq_nonneg (s.2 ^ 2)]
  have h3 : 1 - 2 * s.2 ≤ 1 / (1 + s.2 ^ 2) ^ 2 := by
    rcases le_total 1 s.2 with h | h
    · have : 0 ≤ 1 / (1 + s.2 ^ 2) ^ 2 := by positivity
      linarith
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hs'.le (sub_nonneg.2 h), pow_pos hs' 3, pow_pos hs' 5, pow_pos hs' 4,
        pow_pos hs' 2]
  rw [h1, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 1 / (1 + s.2 ^ 2) ^ 2)]
  calc |e s.1| * (1 - 1 / (1 + s.2 ^ 2) ^ 2) ≤ K * (2 * s.2) :=
        mul_le_mul (he _) (by linarith) (by linarith) hK
    _ = _ := by ring

theorem comb_le {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h : ℝ} {c : Fin 4 → ℝ}
    (hc : ∀ i, |c i| ≤ h) (y : ℝ) : |∑ i, c i * g i y| ≤ 4 * h := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.univ, |c i * g i y| ≤ h := fun i _ => by
    rw [abs_mul, abs_of_nonneg (hg.nonneg i y)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.le_one i y)).trans (hc i)
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem nonlinearFromLinear : NonlinearFromLinear := by
  rintro ⟨C₁, Jy, Jz, Jyy, Jyz, Jzz, Jw, hJherm, hsol⟩ hD g hg
  obtain ⟨C₂, hC₂, hdata⟩ := data_comb hD hg
  let Js : Fin 6 → AA →L[ℂ] AA := ![Jy, Jz, Jyy, Jyz, Jzz, Jw]
  have hJs : ∀ i G, IsHerm G → IsHerm (Js i G) := by
    intro i
    fin_cases i
    exacts [hJherm Jy (by simp), hJherm Jz (by simp), hJherm Jyy (by simp), hJherm Jyz (by simp),
      hJherm Jzz (by simp), hJherm Jw (by simp)]
  let J : XX →L[ℂ] YY := ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun i =>
    (Js i).comp (ContinuousLinearMap.proj c)
  have hJ : ∀ G c i, J G c i = Js i (G c) := fun _ _ _ => rfl
  obtain ⟨δ₀, hδ₀, hfix⟩ := exists_fix o2_PA.1 o2_PA.2 J
  have hJ0 : 0 ≤ ‖J‖ := norm_nonneg J
  let C : ℝ := C₂ * (1 + 4 * ‖J‖) + (4 * |C₁| * C₂ + 8)
  have hC₁ := abs_nonneg C₁
  refine ⟨C, by positivity, δ₀ / C₂, by positivity, fun h hh τ hτ I => ?_⟩
  have hh0 : 0 < h := hh.1
  have hδ : C₂ * h ≤ δ₀ := by
    have := (lt_div_iff₀ hC₂).1 hh.2; linarith
  obtain ⟨j0, G0, hj0, hjh0, hGh0, hjn0, hGn0⟩ := hdata h hh0.le _ (abs_cU hh0.le hτ I)
  obtain ⟨j1, G1, hj1, hjh1, hGh1, hjn1, hGn1⟩ := hdata h hh0.le _ (abs_cV hh0.le hτ I)
  let D : YY := ![j0, j1]
  let S : XX := ![G0, G1]
  have hDh : ∀ c i, IsHerm (D c i) := by
    intro c i; fin_cases c
    · exact hjh0 i
    · exact hjh1 i
  have hSh : ∀ c, IsHerm (S c) := by
    intro c; fin_cases c
    · exact hGh0
    · exact hGh1
  have hDn : ‖D‖ ≤ C₂ * h := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro c; fin_cases c
    · exact hjn0
    · exact hjn1
  have hSn : ‖S‖ ≤ C₂ * h := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro c; fin_cases c
    · exact hGn0
    · exact hGn1
  have hK : IsClosed {G : XX | ∀ c, IsHerm (G c)} := by
    have : {G : XX | ∀ c, IsHerm (G c)} = ⋂ c, (fun G : XX => G c) ⁻¹' {a | IsHerm a} := by
      ext G; simp
    rw [this]
    exact isClosed_iInter fun c => isClosed_herm.preimage (continuous_apply c)
  have hxh : ∀ G : XX, (∀ c, IsHerm (G c)) → ∀ c i, IsHerm ((D + J G) c i) := fun G hG c i =>
    (hDh c i).add (hJs i _ (hG c))
  obtain ⟨G, hG, hGn, hGe⟩ := hfix (C₂ * h) (by positivity) hδ D S hDn hSn _ hK
    (fun c => isHerm_zero) (fun G hG c => ((hSh c).neg).sub (herm_PA (hxh G hG) c))
  set x : YY := D + J G with hx
  have hxn : ‖x‖ ≤ C₂ * (1 + 4 * ‖J‖) * h := by
    calc ‖x‖ ≤ ‖D‖ + ‖J‖ * ‖G‖ := (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm G)
      _ ≤ C₂ * h + ‖J‖ * (4 * (C₂ * h)) := by gcongr
      _ = _ := by ring
  have hw := fun c => hsol (G c) (hG c)
  choose W hWj hWb using hw
  let eu : ℝ → ℝ := fun y => ∑ i, cU h τ I i * g i y
  let ev' : ℝ → ℝ := fun y => ∑ i, cV h τ I i * g i y
  let f : Plane → ℝ × ℝ := fun s => (refE eu s + W 0 s, refE ev' s + W 1 s)
  have hfu : HJ (fu f) (x 0) ((S + G) 0) := HJ.add (j := j0) (k := J G 0) hj0 (hWj 0)
  have hfv : HJ (fv f) (x 1) ((S + G) 1) := HJ.add (j := j1) (k := J G 1) hj1 (hWj 1)
  have hT : ∀ c, (S + G) c = -PA x c := fun c => by
    have h1 : G c = -S c - PA x c := congrFun hGe c
    rw [Pi.add_apply, h1]; abel
  have hCh : ‖x‖ ≤ C * h := by
    refine hxn.trans ?_
    gcongr
    simp only [C]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC₁) hC₂.le]
  have bu : ∀ s ∈ upper, _ := fun s hs => hfu.bounds ((norm_le_pi_norm x 0).trans hCh) hs
  have bv : ∀ s ∈ upper, _ := fun s hs => hfv.bounds ((norm_le_pi_norm x 1).trans hCh) hs
  refine ⟨f, ?_, fun s hs => ⟨graphOp_zero hfu hfv hfu (hT 0) hs,
    graphOp_zero hfu hfv hfv (hT 1) hs⟩, fun s hs a => ⟨(bu s hs).1 a, (bv s hs).1 a⟩,
    fun s hs => ⟨(bu s hs).2.1, (bv s hs).2.1⟩, fun s hs a b => ⟨(bu s hs).2.2 a b,
    (bv s hs).2.2 a b⟩, fun s hs => ?_⟩
  · exact (hfu.smooth.prodMk hfv.smooth)
  · have hs' : 0 < s.2 := hs
    have hW : ∀ c, |W c s| ≤ 4 * |C₁| * C₂ * h * s.2 := fun c => by
      have h1 : ‖G c‖ ≤ 4 * (C₂ * h) := (norm_le_pi_norm G c).trans hGn
      calc |W c s| ≤ C₁ * ‖G c‖ * s.2 := hWb c s hs
        _ ≤ |C₁| * (4 * (C₂ * h)) * s.2 := by gcongr; exact le_abs_self _
        _ = _ := by ring
    have fin : ∀ (e : ℝ → ℝ) (c : Fin 2), (∀ y, |e y| ≤ 4 * h) →
        |refE e s + W c s - e s.1| ≤ C * h * s.2 := fun e c he => by
      have h1 := refE_trace e (by positivity) he hs
      have h2 := hW c
      have h3 : 0 ≤ C₂ * (1 + 4 * ‖J‖) * h * s.2 := by positivity
      have h4 : refE e s + W c s - e s.1 = (refE e s - e s.1) + W c s := by ring
      rw [h4]
      refine (abs_add_le _ _).trans ?_
      simp only [C]
      linarith
    have e1 : edgeData g h τ I s.1 = (eu s.1, ev' s.1) :=
      Prod.ext (uEdge_eq g h τ I s.1) (vEdge_eq g h τ I s.1)
    rw [e1, Prod.norm_def, sup_le_iff]
    exact ⟨fin eu 0 (comb_le hg (abs_cU hh0.le hτ I)), fin ev' 1 (comb_le hg (abs_cV hh0.le hτ I))⟩

end CleanHRT
