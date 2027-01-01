/-
  KristalyOrvenySuruseg.lean
  A kristály kódsűrűsége és az örvény epicikloisa: ugyanaz a szám, két úton bizonyítva.
  Kiinduló megfigyelés: Molnár Gábor (kristály és örvény, a kettő egy); az egyezést ChatGPT (GPT-6)
  vette észre (Drive 04, 2026-12-17); Opus bizonyította mindkét oldalt.

  A. KRISTÁLY (a kódok mélysége).  depth(v) = a v Zeckendorf-felbontásának tagszáma (`Nat.zeckendorf`).
     T(m) = Σ depth(v), v ∈ [F(m), F(m+1))  (az m-edik fordulat teljes kódmélysége, m = n + 2).
     `depth_turn`:   depth(F(m) + u) = depth(u) + 1, ha u < F(m−1)  (a vezető tag F(m));
     `T_closed`:     5·T(m) = (1 − m)·F(m) + 3m·F(m−1)   (pontos zárt alak);
     `lekkerkerker`: T(m)/F(m−1)/m → 1/(φ² + 1)  (az átlagos mélység egy fordulatra jutó növekménye;
                     ismert tétel: Lekkerkerker 1952; itt a mi fordulatainkon, gépileg).
  B. ÖRVÉNY (a húrcsalád burkolója).  A θ ↦ kθ + c szögtérkép húrjai az egységkörön:
     A(θ) = (cos θ, sin θ), B(θ) = (cos(kθ+c), sin(kθ+c)).  E(θ) = (k·A + B)/(k + 1).
     `envelope_on_chord`:  E a húr pontja (k/(k+1) : 1/(k+1) arányban);
     `envelope_tangent`:   E′(θ) párhuzamos a húrral (a burkoló érinti a húrt);
     `envelope_is_epicycloid`: E epiciklois, alapkör a = (k−1)/(k+1), gördülőkör b = 1/(k+1),
                     (a + b)/b = k.  (A maradék-élek határtérképe k = φ^(d+1), c = −2πφ;
                     `SzivivSzog.lean`.)
  C. A KETTŐ EGY.  `kristaly_egy_orveny`: k = φ²-re (az első szívív-osztály, d = 1) a kristály
     átlagos mélységének növekménye pontosan az örvény-epiciklois gördülőkör-sugara:
     lim T(m)/(m·F(m−1)) = b = 1/(φ² + 1), és az alapkör a = 1 − 2b = 1/√5 = tanh(ln φ).
     Amit ez NEM állít: hogy a két mennyiség között közös ok (mechanizmus) van; az nyitott
     (d ≥ 2-re a b_d = 1/(1 + φ^(d+1)) értékhez még nem ismerünk megfelelő kód-statisztikát).

  Fordítás: `lake env lean KristalyOrvenySuruseg.lean` (csak `import Mathlib`).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R16, 2026-12-17. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

namespace KristalyOrvenySuruseg

open Real Filter Topology
open scoped goldenRatio

/-! ## A. Kristály: a kódmélység -/

/-- A Zeckendorf-kód tagjainak száma. -/
def depth (n : ℕ) : ℕ := (Nat.zeckendorf n).length

lemma greatestFib_turn {n u : ℕ} (hu : u < Nat.fib (n + 1)) :
    Nat.greatestFib (Nat.fib (n + 2) + u) = n + 2 := by
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  apply le_antisymm
  · have : Nat.greatestFib (Nat.fib (n + 2) + u) < n + 3 := Nat.greatestFib_lt.mpr (by omega)
    omega
  · exact Nat.le_greatestFib.mpr (by omega)

/-- A fordulat számainak vezető tagja F(m): depth(F(m) + u) = depth(u) + 1. -/
theorem depth_turn {n u : ℕ} (hu : u < Nat.fib (n + 1)) :
    depth (Nat.fib (n + 2) + u) = depth u + 1 := by
  have hpos : 0 < Nat.fib (n + 2) + u := by
    have := Nat.fib_pos.mpr (show 0 < n + 2 by omega); omega
  unfold depth
  rw [Nat.zeckendorf_of_pos hpos, greatestFib_turn hu, List.length_cons, Nat.add_sub_cancel_left]

/-- Az első N szám összes mélysége. -/
def S (N : ℕ) : ℕ := ∑ u ∈ Finset.range N, depth u

/-- Az m-edik fordulat teljes mélysége (m = n + 2): Σ depth(F(m) + u), u < F(m−1). -/
def T (n : ℕ) : ℕ := ∑ u ∈ Finset.range (Nat.fib (n + 1)), depth (Nat.fib (n + 2) + u)

lemma T_eq (n : ℕ) : T n = Nat.fib (n + 1) + S (Nat.fib (n + 1)) := by
  unfold T S
  rw [Finset.sum_congr rfl (fun u hu => depth_turn (Finset.mem_range.mp hu)),
    Finset.sum_add_distrib]
  simp [add_comm]

lemma S_step (n : ℕ) : S (Nat.fib (n + 3)) = S (Nat.fib (n + 2)) + T n := by
  unfold S T
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  rw [show Nat.fib (n + 3) = Nat.fib (n + 2) + Nat.fib (n + 1) by omega, Finset.sum_range_add]

/-- 5·S(F(n+1)) = −(n+1)·F(n+2) + (3n+1)·F(n+1). -/
theorem S_closed (n : ℕ) :
    5 * (S (Nat.fib (n + 1)) : ℤ) = -((n : ℤ) + 1) * Nat.fib (n + 2) + (3 * n + 1) * Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [S, depth]
    | 1, _ => simp [S, depth, Nat.fib_add_two]
    | n + 2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have hs := S_step n
      have ht := T_eq n
      have f3 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        exact_mod_cast Nat.fib_add_two
      have f4 : (Nat.fib (n + 4) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        exact_mod_cast Nat.fib_add_two
      rw [show n + 2 + 1 = n + 3 by ring, show n + 2 + 2 = n + 4 by ring]
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring] at h1
      have hsZ : (S (Nat.fib (n + 3)) : ℤ) = S (Nat.fib (n + 2)) + Nat.fib (n + 1) + S (Nat.fib (n + 1)) := by
        rw [hs, ht]; push_cast; ring
      rw [hsZ, f4, f3]
      rw [f3] at h1
      push_cast at h1 h0 ⊢
      linear_combination h1 + h0

/-- **A kristály zárt alakja.** m = n + 2: 5·T(m) = (1 − m)·F(m) + 3m·F(m−1). -/
theorem T_closed (n : ℕ) :
    5 * (T n : ℤ) = (1 - ((n : ℤ) + 2)) * Nat.fib (n + 2) + 3 * ((n : ℤ) + 2) * Nat.fib (n + 1) := by
  have h := S_closed n
  have ht : (T n : ℤ) = Nat.fib (n + 1) + S (Nat.fib (n + 1)) := by rw [T_eq]; push_cast; ring
  rw [ht]
  linear_combination h

lemma rho_eq : (3 - φ) / 5 = 1 / (φ ^ 2 + 1) := by
  have h := goldenRatio_sq
  have hpos : (0 : ℝ) < φ ^ 2 + 1 := by positivity
  rw [div_eq_div_iff (by norm_num) hpos.ne']
  nlinarith [h]

/-- **Lekkerkerker határértéke a mi fordulatainkon.** Az átlagos kódmélység (T(m)/F(m−1))
egy fordulatra jutó növekménye: T(m)/F(m−1)/m → 1/(φ² + 1). -/
theorem lekkerkerker :
    Tendsto (fun n : ℕ => (T n : ℝ) / Nat.fib (n + 1) / ((n : ℝ) + 2)) atTop
      (𝓝 (1 / (φ ^ 2 + 1))) := by
  rw [← rho_eq]
  -- r(n) = F(n+2)/F(n+1) → φ,  e(n) = 1/(n+2) → 0
  have hr : Tendsto (fun n : ℕ => (Nat.fib (n + 1 + 1) : ℝ) / Nat.fib (n + 1)) atTop (𝓝 φ) :=
    (tendsto_fib_succ_div_fib_atTop).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h0.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply]; push_cast; ring
  have h1e : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) *
      ((Nat.fib (n + 1 + 1) : ℝ) / Nat.fib (n + 1))) atTop (𝓝 ((1 - 0) * φ)) := h1e.mul hr
  have h3 : Tendsto (fun n : ℕ => (3 : ℝ) - ((1 : ℝ) - 1 / ((n : ℝ) + 2)) *
      ((Nat.fib (n + 1 + 1) : ℝ) / Nat.fib (n + 1))) atTop (𝓝 (3 - (1 - 0) * φ)) :=
    (tendsto_const_nhds (x := (3 : ℝ))).sub h2
  have hlim : Tendsto (fun n : ℕ => ((3 : ℝ) - ((1 : ℝ) - 1 / ((n : ℝ) + 2)) *
      ((Nat.fib (n + 1 + 1) : ℝ) / Nat.fib (n + 1))) / 5) atTop (𝓝 ((3 - (1 - 0) * φ) / 5)) :=
    Filter.Tendsto.div_const h3 (5 : ℝ)
  rw [show (3 - (1 - 0) * φ) / 5 = (3 - φ) / 5 by ring] at hlim
  refine hlim.congr (fun n => ?_)
  have hF : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hT : (T n : ℝ) = ((1 - ((n : ℝ) + 2)) * Nat.fib (n + 2) + 3 * ((n : ℝ) + 2) * Nat.fib (n + 1)) / 5 := by
    have := T_closed n
    have h' : ((5 * (T n : ℤ) : ℤ) : ℝ) =
        (((1 - ((n : ℤ) + 2)) * Nat.fib (n + 2) + 3 * ((n : ℤ) + 2) * Nat.fib (n + 1) : ℤ) : ℝ) := by
      rw [this]
    push_cast at h'
    linarith
  rw [hT, show n + 1 + 1 = n + 2 by ring]
  field_simp
  ring

/-! ## B. Örvény: a húrcsalád burkolója epiciklois -/

variable (k c : ℝ)

/-- A burkoló E(θ) = (k·A(θ) + B(θ))/(k + 1), koordinátánként. -/
noncomputable def Ex (θ : ℝ) : ℝ := (k * Real.cos θ + Real.cos (k * θ + c)) / (k + 1)
noncomputable def Ey (θ : ℝ) : ℝ := (k * Real.sin θ + Real.sin (k * θ + c)) / (k + 1)

/-- E a húr pontja: E = (k/(k+1))·A + (1/(k+1))·B. -/
theorem envelope_on_chord (θ : ℝ) (hk : 0 < k) :
    Ex k c θ = k / (k + 1) * Real.cos θ + 1 / (k + 1) * Real.cos (k * θ + c) ∧
    Ey k c θ = k / (k + 1) * Real.sin θ + 1 / (k + 1) * Real.sin (k * θ + c) ∧
    0 < k / (k + 1) ∧ 0 < 1 / (k + 1) ∧ k / (k + 1) + 1 / (k + 1) = 1 := by
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  refine ⟨by unfold Ex; ring, by unfold Ey; ring, by positivity, by positivity, ?_⟩
  field_simp

lemma hasDerivAt_inner (θ : ℝ) : HasDerivAt (fun t => k * t + c) k θ := by
  simpa using ((hasDerivAt_id θ).const_mul k).add_const c

theorem hasDerivAt_Ex (θ : ℝ) :
    HasDerivAt (Ex k c) ((k * (-Real.sin θ) + (-Real.sin (k * θ + c)) * k) / (k + 1)) θ := by
  unfold Ex
  exact (((Real.hasDerivAt_cos θ).const_mul k).add
    ((Real.hasDerivAt_cos (k * θ + c)).comp θ (hasDerivAt_inner k c θ))).div_const (k + 1)

theorem hasDerivAt_Ey (θ : ℝ) :
    HasDerivAt (Ey k c) ((k * Real.cos θ + Real.cos (k * θ + c) * k) / (k + 1)) θ := by
  unfold Ey
  exact (((Real.hasDerivAt_sin θ).const_mul k).add
    ((Real.hasDerivAt_sin (k * θ + c)).comp θ (hasDerivAt_inner k c θ))).div_const (k + 1)

/-- **A burkoló érinti a húrt:** E′(θ) × (B − A) = 0 (a két vektor párhuzamos). -/
theorem envelope_tangent (θ : ℝ) :
    let dx := (k * (-Real.sin θ) + (-Real.sin (k * θ + c)) * k) / (k + 1)
    let dy := (k * Real.cos θ + Real.cos (k * θ + c) * k) / (k + 1)
    (Real.cos (k * θ + c) - Real.cos θ) * dy - (Real.sin (k * θ + c) - Real.sin θ) * dx = 0 := by
  intro dx dy
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq (k * θ + c)
  have : (Real.cos (k * θ + c) - Real.cos θ) * (k * Real.cos θ + Real.cos (k * θ + c) * k) -
      (Real.sin (k * θ + c) - Real.sin θ) * (k * (-Real.sin θ) + (-Real.sin (k * θ + c)) * k) = 0 := by
    linear_combination k * h2 - k * h1
  simp only [dx, dy, mul_div_assoc']
  rw [← sub_div, this, zero_div]

/-- **A burkoló epiciklois:** alapkör a = (k−1)/(k+1), gördülőkör b = 1/(k+1), (a+b)/b = k;
E(θ) = (a+b)(cos θ, sin θ) − b(cos(kθ + c + π), sin(kθ + c + π)). -/
theorem envelope_is_epicycloid (θ : ℝ) (hk : 0 < k) :
    let a := (k - 1) / (k + 1)
    let b := 1 / (k + 1)
    (a + b) / b = k ∧
    Ex k c θ = (a + b) * Real.cos θ - b * Real.cos ((a + b) / b * θ + (c + π)) ∧
    Ey k c θ = (a + b) * Real.sin θ - b * Real.sin ((a + b) / b * θ + (c + π)) := by
  intro a b
  have hk1 : (k + 1) ≠ 0 := by linarith
  have hab : (a + b) / b = k := by
    simp only [a, b]; field_simp; ring
  refine ⟨hab, ?_, ?_⟩
  · rw [hab, show k * θ + (c + π) = (k * θ + c) + π by ring, Real.cos_add_pi]
    simp only [Ex, a, b]; field_simp; ring
  · rw [hab, show k * θ + (c + π) = (k * θ + c) + π by ring, Real.sin_add_pi]
    simp only [Ey, a, b]; field_simp; ring

/-! ## C. A kettő egy -/

/-- **Kristály = örvény (d = 1).** A kristály átlagos kódmélységének egy fordulatra jutó
növekménye pontosan az első szívív-osztály (k = φ²) epicikloisának gördülőkör-sugara,
b = 1/(k + 1) = 1/(φ² + 1); az alapkör a = (k−1)/(k+1) = 1 − 2b = 1/√5 = tanh(ln φ). -/
theorem kristaly_egy_orveny :
    Tendsto (fun n : ℕ => (T n : ℝ) / Nat.fib (n + 1) / ((n : ℝ) + 2)) atTop
      (𝓝 (1 / (φ ^ 2 + 1))) ∧
    (∀ θ c : ℝ, Ex (φ ^ 2) c θ = ((φ ^ 2 - 1) / (φ ^ 2 + 1) + 1 / (φ ^ 2 + 1)) * Real.cos θ -
        1 / (φ ^ 2 + 1) * Real.cos (φ ^ 2 * θ + (c + π))) ∧
    (φ ^ 2 - 1) / (φ ^ 2 + 1) = 1 - 2 * (1 / (φ ^ 2 + 1)) ∧
    (φ ^ 2 - 1) / (φ ^ 2 + 1) = 1 / √5 ∧
    1 / √5 = Real.tanh (Real.log φ) := by
  have hs : (0 : ℝ) < √5 := by positivity
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi : φ = (1 + √5) / 2 := rfl
  have hpos : (0 : ℝ) < φ ^ 2 + 1 := by positivity
  refine ⟨lekkerkerker, ?_, ?_, ?_, ?_⟩
  · intro θ c
    obtain ⟨hab, hx, -⟩ := envelope_is_epicycloid (φ ^ 2) c θ (by positivity)
    rw [hx, hab]
  · field_simp; ring
  · rw [div_eq_div_iff hpos.ne' hs.ne', hphi]; ring_nf; rw [h5]
    have h3 : (√5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, h5]
    rw [h3]; ring
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      Real.exp_log goldenRatio_pos]
    have hφ : φ ≠ 0 := goldenRatio_ne_zero
    rw [inv_goldenRatio]
    rw [show (φ - -ψ) / 2 / ((φ + -ψ) / 2) = (φ + ψ) / (φ - ψ) by ring,
      goldenRatio_add_goldenConj, goldenRatio_sub_goldenConj]

end KristalyOrvenySuruseg

#print axioms KristalyOrvenySuruseg.T_closed
#print axioms KristalyOrvenySuruseg.lekkerkerker
#print axioms KristalyOrvenySuruseg.envelope_tangent
#print axioms KristalyOrvenySuruseg.envelope_is_epicycloid
#print axioms KristalyOrvenySuruseg.kristaly_egy_orveny
