/-
  KetOra.lean
  Két óra, egy hőmérséklet: a Hawking-sugárzás képletének matematikai lánca.

  1. Ha az egyik óra összead (x), a másik szoroz (V = b^x), a V-ben tiszta hullám az x-ben
     hőmérsékleti arányt mutat: e^(2πω/ln b).
  2. A külső időre átszámolva a hőmérséklet κ/2π, minden b > 1 alapra: az alap kiesik.
  3. Az előjelváltás (-1)^(iω/ln b) ára pontosan a Boltzmann-tényező.
  4. Ha a két sorrend különbsége 1, akkor |A|² - |B|² = 1, és az átlagos szám a Planck-képlet;
     ha a két sorrend összege 1, akkor |A|² + |B|² = 1, és a Fermi-képlet.

  Bemenet, nem tétel: hogy van kvantummező (a felcserélési szabály itt feltevés), és hogy a horizontnál
  a két óra kapcsolata V = e^(κv) (általános relativitás). Azt, hogy a fekete lyuk sugároz, ez a fájl
  az egy különbségből nem vezeti le.
  Az eszközök ismertek (Hawking 1975, Unruh 1976, Damour és Ruffini 1976).
  A gondolat (az első művelet a mínusz) és a kérés: Molnár Gábor. Levezetés, formalizálás: Opus (Claude, Anthropic).
-/
import Mathlib

namespace KetOra

open Real Filter Topology MeasureTheory

/-! ### 1. Két óra: a tiszta hullám hőmérsékletet mutat -/

/-- A V órán tiszta hullám, e^(-iV), felbontva az x óra ω rezgésére; t > 0 a szabályozás. -/
noncomputable def amp (b t ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (((t : ℂ) + ω * Complex.I) * x) * Complex.exp (-(((t : ℂ) + Complex.I) * ((b ^ x : ℝ) : ℂ)))

/-- Segédlemma: t^c · e^(-kt) integrálható a pozitív félegyenesen. -/
lemma dom_int {c k : ℝ} (hc : -1 < c) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => t ^ c * exp (-(k * t))) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := c) hc one_pos hk
  simpa [rpow_one, neg_mul] using this

/-- **A Gamma-integrál komplex csillapítással** (a Mathlibben csak valós r-re szerepel). Bizonyítás: a bal oldal
analitikus a jobb félsíkon, a pozitív valós számokon ismert, tehát az azonossági elv szerint mindenütt egyezik. -/
theorem gamma_complex {z : ℂ} (hz : 0 < z.re) {r : ℂ} (hr : 0 < r.re) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (z - 1) * Complex.exp (-(r * t)) = (1 / r) ^ z * Complex.Gamma z := by
  let U : Set ℂ := {w | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let F : ℂ → ℝ → ℂ := fun w t => (t : ℂ) ^ (z - 1) * Complex.exp (-(w * t))
  let F' : ℂ → ℝ → ℂ := fun w t => (t : ℂ) ^ (z - 1) * (Complex.exp (-(w * t)) * (-(t : ℂ)))
  have mcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Set.Ioi 0) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).continuousWithinAt
  have mF : ∀ w, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := fun w =>
    (mcpow.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  have mF' : ∀ w, AEStronglyMeasurable (F' w) (volume.restrict (Set.Ioi 0)) := fun w =>
    (mcpow.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  have nF : ∀ w (t : ℝ), 0 < t → ‖F w t‖ = t ^ (z.re - 1) * exp (-(w.re * t)) := by
    intro w t ht
    simp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    simp
  have iF : ∀ w ∈ U, Integrable (F w) (volume.restrict (Set.Ioi 0)) := by
    intro w hw
    refine Integrable.mono' (dom_int (c := z.re - 1) (by linarith) hw) (mF w) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (nF w t ht).le
  have dF : DifferentiableOn ℂ (fun w => ∫ t in Set.Ioi (0 : ℝ), F w t) U := by
    intro w hw
    have hw' : 0 < w.re := hw
    let S : Set ℂ := {v | w.re / 2 < v.re}
    have hS : S ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp only [Set.mem_ofPred_eq]; linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
      (bound := fun t : ℝ => t ^ z.re * exp (-(w.re / 2 * t))) hS (Eventually.of_forall mF) (iF w hw) (mF' w) ?_
      (dom_int (by linarith) (by linarith)) ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have ht' : 0 < t := ht
      have hv' : w.re / 2 < v.re := hv
      have e : F' v t = F v t * (-(t : ℂ)) := by simp only [F, F']; ring
      rw [e, norm_mul, nF v t ht', norm_neg, Complex.norm_real, Real.norm_of_nonneg ht'.le]
      have e2 : t ^ (z.re - 1) * exp (-(v.re * t)) * t = t ^ z.re * exp (-(v.re * t)) := by
        rw [rpow_sub_one ht'.ne']; field_simp
      rw [e2]
      have : v.re * t ≥ w.re / 2 * t := by nlinarith
      gcongr
    · refine Eventually.of_forall fun t v _ => ?_
      have h1 : HasDerivAt (fun v : ℂ => -(v * (t : ℂ))) (-(t : ℂ)) v := by
        have h := ((hasDerivAt_id' v).mul_const (t : ℂ)).fun_neg
        rwa [one_mul] at h
      exact (h1.cexp).const_mul _
  have dG : DifferentiableOn ℂ (fun w : ℂ => (1 / w) ^ z * Complex.Gamma z) U := by
    intro w hw
    have hw' : 0 < w.re := hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw'
    have hs : 1 / w ∈ Complex.slitPlane := by
      left
      rw [one_div, Complex.inv_re]
      exact div_pos hw' (Complex.normSq_pos.mpr hw0)
    exact (((differentiableAt_const (1 : ℂ)).div differentiableAt_id hw0).cpow_const hs).mul_const _
      |>.differentiableWithinAt
  have freq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), (∫ t in Set.Ioi (0 : ℝ), F w t) = (1 / w) ^ z * Complex.Gamma z := by
    have tend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : ContinuousAt (fun x : ℝ => (x : ℂ)) 1 := by fun_prop
        have h := this.tendsto
        simp only [Complex.ofReal_one] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine tend.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with x hx
    exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hx
  exact (dF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (dG.analyticOnNhd hU) hUc
    (show (1 : ℂ) ∈ U by simp [U]) freq hr

/-- A felbontás zárt alakja: Gamma-függvény. -/
theorem amp_eq {b : ℝ} (hb : 1 < b) {t : ℝ} (ht : 0 < t) (ω : ℝ) :
    amp b t ω = ((log b : ℝ) : ℂ)⁻¹ * ((1 / ((t : ℂ) + Complex.I)) ^ (((t : ℂ) + ω * Complex.I) / log b) *
      Complex.Gamma (((t : ℂ) + ω * Complex.I) / log b)) := by
  have hb0 : 0 < b := by linarith
  have ha : 0 < log b := log_pos hb
  have hac : ((log b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set z : ℂ := ((t : ℂ) + ω * Complex.I) / log b with hz
  have hzre : 0 < z.re := by
    rw [hz, Complex.div_ofReal_re]; simp; positivity
  have hr : 0 < ((t : ℂ) + Complex.I).re := by simpa using ht
  have key := gamma_complex hzre hr
  -- helyettesítés: s = b^x
  have himg : (fun x : ℝ => b ^ x) '' Set.univ = Set.Ioi 0 := by
    ext y; constructor
    · rintro ⟨x, -, rfl⟩; exact rpow_pos_of_pos hb0 x
    · intro hy; exact ⟨logb b y, trivial, rpow_logb hb0 hb.ne' hy⟩
  have hinj : Set.InjOn (fun x : ℝ => b ^ x) Set.univ := fun x _ y _ h =>
    (strictMono_rpow_of_base_gt_one hb).injective h
  have hder : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => b ^ x) (b ^ x * log b) Set.univ x :=
    fun x _ => (hasStrictDerivAt_const_rpow hb0 x).hasDerivAt.hasDerivWithinAt
  have cv := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder hinj
    (fun s : ℝ => (s : ℂ) ^ (z - 1) * Complex.exp (-(((t : ℂ) + Complex.I) * s)))
  rw [himg, setIntegral_univ, key] at cv
  rw [cv, amp, ← integral_const_mul]
  congr 1; ext x
  have hbx : 0 < b ^ x := rpow_pos_of_pos hb0 x
  rw [abs_of_pos (by positivity), Complex.real_smul]
  have e1 : ((b ^ x : ℝ) : ℂ) ^ (z - 1) = Complex.exp (((t : ℂ) + ω * Complex.I) * x) / ((b ^ x : ℝ) : ℂ) := by
    have hne : ((b ^ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hbx.ne'
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hbx.le,
      log_rpow hb0]
    congr 2
    rw [hz]; push_cast; field_simp
  rw [e1]
  have hne : ((b ^ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hbx.ne'
  push_cast
  field_simp

/-- A határalak (t = 0) normája. -/
lemma norm_limit {ν : ℝ} :
    ‖(1 / Complex.I) ^ ((ν : ℂ) * Complex.I)‖ = exp (π * ν / 2) := by
  have h : (1 / Complex.I) = -Complex.I := by simp
  rw [h, Complex.cpow_def_of_ne_zero (by simp), Complex.log_neg_I, Complex.norm_exp]
  congr 1
  simp
  ring

/-- **1. tétel (hőmérséklet).** A két előjelű rezgés súlyának aránya e^(2πω/ln b)-hez tart, ha a szabályozás megszűnik. -/
theorem thermal_ratio {b : ℝ} (hb : 1 < b) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun t : ℝ => ‖amp b t ω‖ ^ 2 / ‖amp b t (-ω)‖ ^ 2) (𝓝[>] 0) (𝓝 (exp (2 * π * ω / log b))) := by
  have ha : 0 < log b := log_pos hb
  have hac : ((log b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  -- a zárt alak normája folytonos t = 0-ban
  let G : ℝ → ℝ → ℂ := fun w t => (1 / ((t : ℂ) + Complex.I)) ^ (((t : ℂ) + w * Complex.I) / log b) *
      Complex.Gamma (((t : ℂ) + w * Complex.I) / log b)
  have hcont : ∀ w : ℝ, w ≠ 0 → ContinuousAt (G w) 0 := by
    intro w hw
    have c1 : ContinuousAt (fun t : ℝ => ((t : ℂ) + w * Complex.I) / log b) 0 := by fun_prop
    have c2 : ContinuousAt (fun t : ℝ => 1 / ((t : ℂ) + Complex.I)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have c3 : ContinuousAt (fun t : ℝ => (1 / ((t : ℂ) + Complex.I)) ^ (((t : ℂ) + w * Complex.I) / log b)) 0 := by
      refine ContinuousAt.cpow c2 c1 ?_
      right; simp
    have c4 : ContinuousAt (fun t : ℝ => Complex.Gamma (((t : ℂ) + w * Complex.I) / log b)) 0 := by
      refine ContinuousAt.comp (f := fun t : ℝ => ((t : ℂ) + w * Complex.I) / log b) (g := Complex.Gamma) ?_ c1
      refine (Complex.differentiableAt_Gamma _ ?_).continuousAt
      intro m h
      have := congrArg Complex.im h
      rw [Complex.div_ofReal_im] at this
      simp at this
      rcases this with h | h
      · exact hw h
      · rcases h with h | h | h <;> linarith
    exact c3.mul c4
  have hval : ∀ w : ℝ, ‖G w 0‖ = exp (π * (w / log b) / 2) * ‖Complex.Gamma (((w / log b : ℝ) : ℂ) * Complex.I)‖ := by
    intro w
    have e : (((0 : ℝ) : ℂ) + w * Complex.I) / log b = ((w / log b : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp; ring
    simp only [G, e, norm_mul]
    rw [show ((0 : ℝ) : ℂ) + Complex.I = Complex.I by simp, norm_limit]
  have hconj : ∀ ν : ℝ, ‖Complex.Gamma (((-ν : ℝ) : ℂ) * Complex.I)‖ = ‖Complex.Gamma ((ν : ℂ) * Complex.I)‖ := by
    intro ν
    have : ((-ν : ℝ) : ℂ) * Complex.I = (starRingEnd ℂ) ((ν : ℂ) * Complex.I) := by simp
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  have hG0 : Complex.Gamma (((ω / log b : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m h
    have := congrArg Complex.im h
    simp at this
    rcases this with h | h | h | h <;> linarith
  have hneg0 : ‖G (-ω) 0‖ ^ 2 ≠ 0 := by
    rw [hval, neg_div, hconj]
    have := norm_pos_iff.mpr hG0
    positivity
  have lim : Tendsto (fun t : ℝ => ‖G ω t‖ ^ 2 / ‖G (-ω) t‖ ^ 2) (𝓝[>] 0) (𝓝 (‖G ω 0‖ ^ 2 / ‖G (-ω) 0‖ ^ 2)) := by
    have h1 := ((hcont ω hω.ne').norm.pow 2)
    have h2 := ((hcont (-ω) (by linarith)).norm.pow 2)
    exact (h1.div h2 hneg0).tendsto.mono_left nhdsWithin_le_nhds
  have val : ‖G ω 0‖ ^ 2 / ‖G (-ω) 0‖ ^ 2 = exp (2 * π * ω / log b) := by
    rw [hval, hval, neg_div, hconj]
    have := norm_pos_iff.mpr hG0
    rw [mul_pow, mul_pow, mul_div_mul_right _ _ (by positivity), ← exp_natCast_mul, ← exp_natCast_mul, ← exp_sub]
    congr 1; push_cast; ring
  rw [val] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change _ = ‖amp b t ω‖ ^ 2 / ‖amp b t (-ω)‖ ^ 2
  rw [amp_eq hb ht', amp_eq hb ht', norm_mul (((log b : ℝ) : ℂ)⁻¹), norm_mul (((log b : ℝ) : ℂ)⁻¹), mul_pow, mul_pow]
  have : ‖((log b : ℝ) : ℂ)⁻¹‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.mpr (inv_ne_zero hac); positivity
  rw [mul_div_mul_left _ _ this]

/-! ### 2. A külső idő: az alap kiesik -/

/-- A hőmérséklet lépésegységben. -/
noncomputable def temp (b : ℝ) : ℝ := log b / (2 * π)

/-- Az 1. tétel aránya e^(ω/T), T = ln b/2π. -/
theorem ratio_is_boltzmann (b ω : ℝ) : exp (2 * π * ω / log b) = exp (ω / temp b) := by
  unfold temp; congr 1; rw [div_div_eq_mul_div]; ring

/-- Egy lépés külső ideje ln b/κ: ennyi idő alatt lesz V = e^(κv) b-szeres. -/
theorem step_time {b κ : ℝ} (hb : 1 < b) (hκ : κ ≠ 0) (v : ℝ) :
    exp (κ * (v + log b / κ)) = b * exp (κ * v) := by
  rw [mul_add, exp_add, mul_div_cancel₀ _ hκ, exp_log (by linarith), mul_comm]

/-- **2. tétel.** A külső időben a hőmérséklet κ/2π, minden b > 1 alapra: a φ kiesik. -/
theorem outside_temp {b : ℝ} (hb : 1 < b) {κ : ℝ} (hκ : κ ≠ 0) : temp b / (log b / κ) = κ / (2 * π) := by
  have := (log_pos hb).ne'
  have := pi_pos.ne'
  unfold temp; field_simp

/-! ### 3. A mínusz adja a hőt -/

/-- **3. tétel.** A hullám átvitele a horizont túloldalára (u ↦ -u) pontosan a Boltzmann-tényezővel szorozza a súlyát. -/
theorem minus_gives_heat {u : ℝ} (hu : 0 < u) (a ω : ℝ) :
    ‖(-(u : ℂ)) ^ (((ω / a : ℝ) : ℂ) * Complex.I)‖ ^ 2
      = exp (-(2 * π * ω / a)) * ‖(u : ℂ) ^ (((ω / a : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have l1 : Complex.log (-(u : ℂ)) = (log u : ℝ) + π * Complex.I := by
    rw [← neg_one_mul, mul_comm, Complex.log_ofReal_mul hu (by norm_num), Complex.log_neg_one]
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hu'), Complex.cpow_def_of_ne_zero hu', l1,
    ← Complex.ofReal_log hu.le, Complex.norm_exp, Complex.norm_exp, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
  congr 1
  simp
  ring

/-- Előjelváltás nélkül a súly mindig 1: nincs hőmérséklet. -/
theorem no_minus_no_heat {u : ℝ} (hu : 0 < u) (a ω : ℝ) :
    ‖(u : ℂ) ^ (((ω / a : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp

/-! ### 4. Egy különbség, amelynek az értéke 1 -/

section Mezo
variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **4. tétel, a) (különbség).** Ha a két sorrend különbsége 1, az átszámolt művelet két sorrendjének
különbsége |A|² - |B|². -/
theorem commutator_transform {a a' c c' : R} (h1 : a * a' - a' * a = 1) (h2 : c * c' - c' * c = 1)
    (h3 : a * c = c * a) (h4 : a' * c' = c' * a') (A B : ℂ) :
    (A • a + B • c') * (star A • a' + star B • c) - (star A • a' + star B • c) * (A • a + B • c')
      = ((‖A‖ ^ 2 - ‖B‖ ^ 2 : ℝ) : ℂ) • (1 : R) := by
  have e1 : a * a' = 1 + a' * a := by rw [← h1]; abel
  have e2 : c * c' = 1 + c' * c := by rw [← h2]; abel
  have nA : A * star A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj A
  have nB : B * star B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj B
  rw [Complex.ofReal_sub, ← nA, ← nB]
  simp only [add_mul, mul_add, smul_mul_smul_comm, e1, e2, h3, ← h4, smul_add, sub_smul]
  rw [mul_comm (star A) A, mul_comm (star B) B, mul_comm (star B) A, mul_comm (star A) B]
  abel

/-- **4. tétel, b) (összeg).** Ha a két sorrend összege 1, az átszámolt műveletre |A|² + |B|² áll. -/
theorem anticommutator_transform {a a' c c' : R} (h1 : a * a' + a' * a = 1) (h2 : c * c' + c' * c = 1)
    (h3 : a * c = -(c * a)) (h4 : a' * c' = -(c' * a')) (A B : ℂ) :
    (A • a + B • c') * (star A • a' + star B • c) + (star A • a' + star B • c) * (A • a + B • c')
      = ((‖A‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) • (1 : R) := by
  have e1 : a * a' = 1 - a' * a := by rw [← h1]; abel
  have e2 : c * c' = 1 - c' * c := by rw [← h2]; abel
  have nA : A * star A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj A
  have nB : B * star B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj B
  rw [Complex.ofReal_add, ← nA, ← nB]
  simp only [add_mul, mul_add, smul_mul_smul_comm, e1, e2, h3, h4, smul_sub, add_smul, smul_neg]
  rw [mul_comm (star A) A, mul_comm (star B) B, mul_comm (star B) A, mul_comm (star A) B]
  abel

/-- Az átszámolt művelet átlagos száma az üres állapotban |B|². (E: várható érték; az üres állapotot a és c nullázza.) -/
theorem mean_number {a a' c c' : R} (E : R →ₗ[ℂ] ℂ) (hE : E 1 = 1)
    (ha : ∀ x, E (x * a) = 0) (hc : ∀ x, E (x * c) = 0) (ha' : ∀ x, E (a' * x) = 0)
    (s : ℂ) (h2 : c * c' = 1 + s • (c' * c)) (A B : ℂ) :
    E ((star A • a' + star B • c) * (A • a + B • c')) = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
  have nB : star B * B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]; simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj B
  simp only [add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul, ha, ha', h2, hE, hc, smul_eq_mul]
  rw [← nB]; ring

end Mezo

/-- **5. tétel (Planck).** A 3. tétel arányával és a D értékű különbséggel a szám pontosan D/(e^(2πω/a) - 1);
a Planck-képletet D = 1 adja. -/
theorem planck {A B a ω D : ℝ} (ha : 0 < a) (hω : 0 < ω) (hr : B ^ 2 = exp (-(2 * π * ω / a)) * A ^ 2)
    (hd : A ^ 2 - B ^ 2 = D) : B ^ 2 = D / (exp (2 * π * ω / a) - 1) := by
  have h1 : 1 < exp (2 * π * ω / a) := one_lt_exp_iff.mpr (by positivity)
  have h0 := exp_pos (2 * π * ω / a)
  rw [exp_neg] at hr
  have : A ^ 2 = exp (2 * π * ω / a) * B ^ 2 := by rw [hr]; field_simp
  rw [eq_div_iff (by linarith)]
  linarith

/-- Összeggel a Fermi-képlet jön ki, ugyanazzal a hőmérséklettel. -/
theorem fermi {A B a ω : ℝ} (hr : B ^ 2 = exp (-(2 * π * ω / a)) * A ^ 2)
    (hd : A ^ 2 + B ^ 2 = 1) : B ^ 2 = 1 / (exp (2 * π * ω / a) + 1) := by
  have h0 := exp_pos (2 * π * ω / a)
  rw [exp_neg] at hr
  have : A ^ 2 = exp (2 * π * ω / a) * B ^ 2 := by rw [hr]; field_simp
  rw [eq_div_iff (by linarith)]
  linarith

/-- Az átszámolás maga is boost: ha tanh r = e^(-πω/a), akkor sinh² r a Planck-képlet. -/
theorem planck_is_boost {r a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (hr : tanh r = exp (-(π * ω / a))) :
    sinh r ^ 2 = 1 / (exp (2 * π * ω / a) - 1) := by
  refine planck (A := cosh r) ha hω ?_ (cosh_sq_sub_sinh_sq r)
  have hc := cosh_pos r
  rw [tanh_eq_sinh_div_cosh, div_eq_iff hc.ne'] at hr
  rw [hr, mul_pow, ← exp_natCast_mul]
  congr 2; push_cast; ring

/-! ### 5. Az egész lánc egy tételben -/

/-- **A lánc.** Szorzó óra (b > 1), előjelváltás és egységnyi különbség együtt a κ/2π hőmérsékletű Planck-képletet adja:
W = ωκ/ln b a külső időben mért rezgés, és a szám 1/(e^(2πW/κ) - 1), amelyben b már nem szerepel. -/
theorem chain {b κ W A B : ℝ} (hb : 1 < b) (hκ : 0 < κ) (hW : 0 < W) {u : ℝ} (hu : 0 < u)
    (hr : B ^ 2 = ‖(-(u : ℂ)) ^ (((W * (log b / κ) / log b : ℝ) : ℂ) * Complex.I)‖ ^ 2 * A ^ 2)
    (hd : A ^ 2 - B ^ 2 = 1) : B ^ 2 = 1 / (exp (W / (κ / (2 * π))) - 1) := by
  have ha := log_pos hb
  rw [minus_gives_heat hu, no_minus_no_heat hu, mul_one] at hr
  have := planck ha (by positivity) hr hd
  rw [this]
  congr 3
  have := pi_pos.ne'
  field_simp

end KetOra

#print axioms KetOra.gamma_complex
#print axioms KetOra.amp_eq
#print axioms KetOra.thermal_ratio
#print axioms KetOra.ratio_is_boltzmann
#print axioms KetOra.no_minus_no_heat
#print axioms KetOra.outside_temp
#print axioms KetOra.step_time
#print axioms KetOra.minus_gives_heat
#print axioms KetOra.commutator_transform
#print axioms KetOra.anticommutator_transform
#print axioms KetOra.mean_number
#print axioms KetOra.planck
#print axioms KetOra.fermi
#print axioms KetOra.planck_is_boost
#print axioms KetOra.chain
