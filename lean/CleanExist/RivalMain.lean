import CleanExist.RivalTopo

/-!
# Rivals, part 6: every candidate has the points of the small graph
-/

open Filter Topology Set

noncomputable section
namespace CleanHRT.Rival

variable {e : ℝ → ℝ × ℝ} {σ : Space → ℝ} {R O : Set Space} {S : Surface} {K : ℝ}

lemma continuous_NN : Continuous NN := by unfold NN mink; fun_prop

lemma NN_eq (p : Bulk) :
    NN p = 1 - (p 0 - p 1) * (p 0 + p 1) + (p 2) ^ 2 + (p 3) ^ 2 := by
  simp only [NN, mink]; ring

lemma NN_nonneg {p : Bulk} (hK : K ≤ 1 / 100) (h1 : |p 0 - p 1| ≤ K) (h2 : |p 0 + p 1| ≤ K) :
    0 ≤ NN p := by
  have h0 : 0 ≤ K := (abs_nonneg _).trans h1
  have h3 : |(p 0 - p 1) * (p 0 + p 1)| ≤ 1 := by
    rw [abs_mul]
    calc |p 0 - p 1| * |p 0 + p 1| ≤ K * K := by gcongr
      _ ≤ 1 := by nlinarith
  rw [NN_eq]; linarith [le_abs_self ((p 0 - p 1) * (p 0 + p 1)), sq_nonneg (p 2), sq_nonneg (p 3)]

/-- Null coordinates on the edge. -/
lemma edge_uv (h : Side (edgeOf e) σ R O) {q : Bulk} (hq : q ∈ cl σ R) (h0 : q 3 = 0) :
    q 0 - q 1 = (e (q 2)).1 ∧ q 0 + q 1 = (e (q 2)).2 := by
  obtain ⟨h1, h2⟩ := h.on_edge hq h0
  rw [h1, h2]; simp only [edgeOf]; constructor <;> ring

lemma edge_small (h : Side (edgeOf e) σ R O) (he : EdgeOK K e) {q : Bulk} (hq : q ∈ cl σ R)
    (h0 : q 3 = 0) : |q 0 - q 1| ≤ K ∧ |q 0 + q 1| ≤ K := by
  obtain ⟨h1, h2⟩ := edge_uv h hq h0
  rw [h1, h2]
  exact ⟨(norm_fst_le _).trans (he.small _), (norm_snd_le _).trans (he.small _)⟩

/-- A linear function of `(t, x)` is bounded on the surface by its bound on the edge. -/
lemma lin_bound (hp : PatchEq) (hS : IsSpacelikeSurface S) (hE : IsExtremal S)
    (h : Side (edgeOf e) σ R O) (hcar : S.carrier = {q | q ∈ cl σ R ∧ 0 < q 3})
    (he : EdgeOK K e) (hK : K ≤ 1 / 100) {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (hb : ∀ q ∈ cl σ R, q 3 = 0 → α * q 0 + β * q 1 ≤ K) {p : Bulk} (hpm : p ∈ cl σ R) :
    α * p 0 + β * p 1 ≤ K := by
  by_contra hlt
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (he.small 0)
  set g := α * p 0 + β * p 1 - K with hg
  have hg0 : 0 < g := by linarith
  set ε := g / (4 * (|NN p| + 1)) with hε
  set ε' := g / (4 * (|p 3| + 1)) with hε'
  have hε0 : 0 < ε := by positivity
  have hε0' : 0 < ε' := by positivity
  have k1 : ε * NN p ≤ g / 4 := by
    calc ε * NN p ≤ ε * (|NN p| + 1) := by gcongr; linarith [le_abs_self (NN p)]
      _ = g / 4 := by rw [hε]; field_simp
  have k2 : ε' * p 3 ≤ g / 4 := by
    calc ε' * p 3 ≤ ε' * (|p 3| + 1) := by gcongr; linarith [le_abs_self (p 3)]
      _ = g / 4 := by rw [hε']; field_simp
  have hNc := continuous_NN
  obtain ⟨q, hq, hq3, -, hm⟩ := h.exists_max
    (H := fun q : Bulk => α * q 0 + β * q 1 - K - ε * NN q - ε' * q 3) (by fun_prop) hpm
    (by
      filter_upwards [h.coercive hε0 0, mem_inf_of_right (mem_principal_self _)] with q h1 hq
      have h2 : α * q 0 ≤ |q 0| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hα)
      have h3 : β * q 1 ≤ |q 1| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hβ)
      have h4 : 0 ≤ ε' * q 3 := mul_nonneg hε0'.le hq.1
      linarith)
    (fun q hq h0 => by
      have h1 := hb q hq h0
      have h2 := edge_small h he hq h0
      have h3 : 0 ≤ ε * NN q := mul_nonneg hε0.le (NN_nonneg hK h2.1 h2.2)
      simp only [h0, mul_zero]
      linarith)
  rw [← hcar] at hm
  have hqc : q ∈ S.carrier := by rw [hcar]; exact ⟨hq, hq3⟩
  obtain ⟨c1, c2, m1, m2, h1, h2, β1, β2, F⟩ := exists_frame hp hS hE hqc
  exact F.no_max_linear hq3 hε0' hm

lemma uv_bound (hp : PatchEq) (hS : IsSpacelikeSurface S) (hE : IsExtremal S)
    (h : Side (edgeOf e) σ R O) (hcar : S.carrier = {q | q ∈ cl σ R ∧ 0 < q 3})
    (he : EdgeOK K e) (hK : K ≤ 1 / 100) {p : Bulk} (hpm : p ∈ cl σ R) :
    |p 0 - p 1| ≤ K ∧ |p 0 + p 1| ≤ K := by
  have L := fun {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) hb =>
    lin_bound hp hS hE h hcar he hK (α := α) (β := β) hα hβ hb hpm
  have E := fun q hq h0 => edge_small (q := q) h he hq h0
  have b1 := L (α := 1) (β := -1) (by simp) (by simp) fun q hq h0 => by
    linarith [(abs_le.1 (E q hq h0).1).2]
  have b2 := L (α := -1) (β := 1) (by simp) (by simp) fun q hq h0 => by
    linarith [(abs_le.1 (E q hq h0).1).1]
  have b3 := L (α := 1) (β := 1) (by simp) (by simp) fun q hq h0 => by
    linarith [(abs_le.1 (E q hq h0).2).2]
  have b4 := L (α := -1) (β := -1) (by simp) (by simp) fun q hq h0 => by
    linarith [(abs_le.1 (E q hq h0).2).1]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The two null components of the graph, closed up by the edge. -/
def UU (e : ℝ → ℝ × ℝ) (f : Plane → ℝ × ℝ) : Plane → ℝ := closeUp (fu f) fun y => (e y).1
def VV (e : ℝ → ℝ × ℝ) (f : Plane → ℝ × ℝ) : Plane → ℝ := closeUp (fv f) fun y => (e y).2

variable {f : Plane → ℝ × ℝ}

lemma UU_of_pos {s : Plane} (hs : 0 < s.2) : UU e f s = fu f s := by simp [UU, closeUp, hs]
lemma VV_of_pos {s : Plane} (hs : 0 < s.2) : VV e f s = fv f s := by simp [VV, closeUp, hs]
lemma UU_zero (y : ℝ) : UU e f (y, 0) = (e y).1 := by simp [UU, closeUp]
lemma VV_zero (y : ℝ) : VV e f (y, 0) = (e y).2 := by simp [VV, closeUp]

lemma UU_cont (he : EdgeOK K e) (hf : SmallSol K e f) : Continuous (UU e f) :=
  closeUp_cont hf.smooth.continuousOn.fst he.smooth.continuous.fst fun s hs =>
    (norm_fst_le (f s - e s.1)).trans (hf.trace s hs)

lemma VV_cont (he : EdgeOK K e) (hf : SmallSol K e f) : Continuous (VV e f) :=
  closeUp_cont hf.smooth.continuousOn.snd he.smooth.continuous.snd fun s hs =>
    (norm_snd_le (f s - e s.1)).trans (hf.trace s hs)

lemma UV_bound (he : EdgeOK K e) (hb : ∀ s ∈ upper, ‖f s‖ ≤ K) (s : Plane) :
    |UU e f s| ≤ K ∧ |VV e f s| ≤ K := by
  by_cases hs : 0 < s.2
  · rw [UU_of_pos hs, VV_of_pos hs]
    exact ⟨(norm_fst_le _).trans (hb s hs), (norm_snd_le _).trans (hb s hs)⟩
  · simp only [UU, VV, closeUp, ite_eq_right hs]
    exact ⟨(norm_fst_le _).trans (he.small _), (norm_snd_le _).trans (he.small _)⟩

/-- `|δ|²`. -/
def QQ (e : ℝ → ℝ × ℝ) (f : Plane → ℝ × ℝ) (q : Bulk) : ℝ :=
  (q 0 - q 1 - UU e f (q 2, q 3)) ^ 2 + (q 0 + q 1 - VV e f (q 2, q 3)) ^ 2

lemma cmp_eq (lam ε : ℝ) (q : Bulk) :
    cmp (UU e f) (VV e f) lam ε q = QQ e f q - lam * (1 + q 3) - ε * NN q := by
  simp only [cmp, QQ]; ring

/-- **Comparison.** The surface lies in the graph. -/
theorem in_graph (hp : PatchEq) (hS : IsSpacelikeSurface S) (hE : IsExtremal S)
    (h : Side (edgeOf e) σ R O) (hcar : S.carrier = {q | q ∈ cl σ R ∧ 0 < q 3})
    (he : EdgeOK K e) (hf : SmallSol K e f) (hb : ∀ s ∈ upper, ‖f s‖ ≤ K) (hK : K ≤ 1 / 100)
    {p : Bulk} (hpm : p ∈ S.carrier) :
    p 0 - p 1 = fu f (p 2, p 3) ∧ p 0 + p 1 = fv f (p 2, p 3) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (he.small 0)
  have uv := fun {q} (hq : q ∈ cl σ R) => uv_bound hp hS hE h hcar he hK hq
  have hN := fun {q} (hq : q ∈ cl σ R) => NN_nonneg hK (uv hq).1 (uv hq).2
  have dl : ∀ q ∈ cl σ R, |q 0 - q 1 - UU e f (q 2, q 3)| ≤ 2 * K ∧
      |q 0 + q 1 - VV e f (q 2, q 3)| ≤ 2 * K := fun q hq => by
    have h1 := uv hq; have h2 := UV_bound he hb (q 2, q 3)
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  have Qb : ∀ q ∈ cl σ R, QQ e f q ≤ 8 * K ^ 2 := fun q hq => by
    have h1 := dl q hq
    have h2 := sq_le_sq' (abs_le.1 h1.1).1 (abs_le.1 h1.1).2
    have h3 := sq_le_sq' (abs_le.1 h1.2).1 (abs_le.1 h1.2).2
    unfold QQ; linarith
  have Q0 : ∀ q ∈ cl σ R, q 3 = 0 → QQ e f q = 0 := fun q hq h0 => by
    obtain ⟨h1, h2⟩ := edge_uv h hq h0
    unfold QQ; rw [h0, UU_zero, VV_zero, h1, h2]; ring
  have hpc := hpm
  rw [hcar] at hpc
  by_contra hne
  have hQp : 0 < QQ e f p := by
    have h0 : 0 ≤ QQ e f p := by unfold QQ; positivity
    refine lt_of_le_of_ne h0 fun h1 => hne ?_
    unfold QQ at h1
    rw [UU_of_pos hpc.2, VV_of_pos hpc.2] at h1
    have a1 := sq_nonneg (p 0 - p 1 - fu f (p 2, p 3))
    have a2 := sq_nonneg (p 0 + p 1 - fv f (p 2, p 3))
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  -- the least `Λ` with `Q ≤ Λ (1 + z)`
  set W := (fun q : Bulk => QQ e f q / (1 + q 3)) '' S.carrier with hW
  have hbdd : BddAbove W := by
    refine ⟨8 * K ^ 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [hcar] at hq
    have : 0 < 1 + q 3 := by linarith [hq.2]
    refine (div_le_iff₀ this).2 ((Qb q hq.1).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (by linarith [hq.2])
  have hΛp : 0 < sSup W := lt_of_lt_of_le (div_pos hQp (by linarith [hpc.2] : 0 < 1 + p 3))
    (le_csSup hbdd ⟨p, hpm, rfl⟩)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = sSup W / 2 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by linarith
  have hQle : ∀ q ∈ S.carrier, QQ e f q ≤ 2 * lam * (1 + q 3) := fun q hq => by
    have h1 : QQ e f q / (1 + q 3) ≤ sSup W := le_csSup hbdd ⟨q, hq, rfl⟩
    rw [hcar] at hq
    have : 0 < 1 + q 3 := by linarith [hq.2]
    rw [div_le_iff₀ this] at h1; rw [hlam]; linarith
  obtain ⟨_, ⟨r, hr, rfl⟩, hr2⟩ := exists_lt_of_lt_csSup (s := W) ⟨_, ⟨p, hpm, rfl⟩⟩
    (show lam < sSup W by linarith)
  have hrc := hr
  rw [hcar] at hrc
  have hr2 : lam * (1 + r 3) < QQ e f r := (lt_div_iff₀ (by linarith [hrc.2])).1 hr2
  set g := QQ e f r - lam * (1 + r 3) with hg
  have hg0 : 0 < g := by linarith
  set ε := g / (2 * (|NN r| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have k1 : ε * NN r ≤ g / 2 := by
    calc ε * NN r ≤ ε * (|NN r| + 1) := by gcongr; linarith [le_abs_self (NN r)]
      _ = g / 2 := by rw [hε]; field_simp
  have hHr : 0 < cmp (UU e f) (VV e f) lam ε r := by rw [cmp_eq]; linarith
  have hNc := continuous_NN
  have hUc := UU_cont he hf
  have hVc := VV_cont he hf
  obtain ⟨q, hq, hq3, hqr, hm⟩ := h.exists_max (H := cmp (UU e f) (VV e f) lam ε)
    (by unfold cmp; fun_prop) hrc.1
    (by
      filter_upwards [h.coercive hε0 (8 * K ^ 2), mem_inf_of_right (mem_principal_self _)]
        with q h1 hq
      refine le_trans ?_ hHr.le
      rw [cmp_eq]
      have h2 : 0 ≤ lam * (1 + q 3) := mul_nonneg hlam0.le (by linarith [hq.1])
      linarith [Qb q hq, abs_nonneg (q 0), abs_nonneg (q 1)])
    (fun q hq h0 => by
      refine lt_of_le_of_lt ?_ hHr
      rw [cmp_eq, Q0 q hq h0, h0]
      linarith [mul_nonneg hε0.le (hN hq)])
  rw [← hcar] at hm
  have hqc : q ∈ S.carrier := by rw [hcar]; exact ⟨hq, hq3⟩
  obtain ⟨c1, c2, m1, m2, h1, h2, β1, β2, F⟩ := exists_frame hp hS hE hqc
  have hUq : UU e f (q 2, q 3) = fu f (q 2, q 3) := UU_of_pos hq3
  have hVq : VV e f (q 2, q 3) = fv f (q 2, q 3) := VV_of_pos hq3
  have hdl := dl q hq
  have hQq : 0 < QQ e f q := by
    have h3 := lt_of_lt_of_le hHr hqr
    rw [cmp_eq] at h3
    linarith [mul_nonneg hε0.le (hN hq), mul_pos hlam0 (by linarith : 0 < 1 + q 3)]
  have hQl := hQle q hqc
  unfold QQ at hQq hQl
  rw [hUq, hVq] at hdl hQq hQl
  refine F.no_max_cmp hq3 hK hf hdl.1 hdl.2 hQq hQl (lam := lam) (ε := ε) fun x hx => ?_
  have h3 := hm hx
  have hx3 : 0 < x 3 := by rw [hcar] at hx; exact hx.2
  have e1 : ∀ y : Bulk, 0 < y 3 →
      cmp (UU e f) (VV e f) lam ε y = cmp (fu f) (fv f) lam ε y := fun y hy => by
    simp only [cmp]
    rw [UU_of_pos (e := e) (f := f) (s := (y 2, y 3)) hy,
      VV_of_pos (e := e) (f := f) (s := (y 2, y 3)) hy]
  simp only [mem_ofPred_eq] at h3 ⊢
  rwa [e1 x hx3, e1 q hq3] at h3

end CleanHRT.Rival
