/-
  FenyOra.lean
  Ugyanaz a fényóra a horizont két oldalán, és a lépés meg a visszhangköz viszonya.

  Kiegészítés a HorizonStep.lean-hez („Kint, bent, kint”, 8. vázlat, 6–8. tétel).
  Fizikai bemenet (nem itt bizonyított): a Kruskal-koordináták U = ∓e^(κ(x−t)), V = e^(κ(x+t)),
  ahol x a teknős-koordináta (r_*); a sugárirányú (Kerr-nél tengelyirányú) fény U = áll. vagy V = áll.;
  a Hawking-periódus 2π/κ; és (feltevésként) az egyenletes területadag.

  Molnár Gábor: a kérdés (kösd össze a fénnyel). Levezetés és formalizálás: Opus (Anthropic).
-/
import Spek.HorizonStep

namespace FenyOra

open Real Filter Topology

/-! ### 1. Kint: két nyugvó gömb között pattogó fény -/

/-- Kruskal-koordináták kint (x = r_*, t = Schwarzschild-idő). -/
noncomputable def U (κ t x : ℝ) : ℝ := -exp (κ * (x - t))
noncomputable def V (κ t x : ℝ) : ℝ := exp (κ * (x + t))

/-- Kifelé menő fényút, d = Δr_*: U marad, V szorzódik k²-tel (k = e^(κd)). -/
theorem leg_out (κ t x d : ℝ) :
    U κ (t + d) (x + d) = U κ t x ∧ V κ (t + d) (x + d) = exp (κ * d) ^ 2 * V κ t x := by
  constructor
  · unfold U; congr 2; ring
  · unfold V; rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring

/-- Befelé jövő fényút: V marad, U osztódik k²-tel. -/
theorem leg_in (κ t x d : ℝ) :
    V κ (t + d) (x - d) = V κ t x ∧ U κ (t + d) (x - d) = U κ t x / exp (κ * d) ^ 2 := by
  constructor
  · unfold V; congr 1; ring
  · unfold U; rw [← exp_natCast_mul, neg_div, ← exp_sub]; congr 2; push_cast; ring

/-- Egy oda-vissza út: (U, V) ↦ (U/k², k²V). -/
theorem round_trip (κ t x d : ℝ) :
    U κ (t + 2 * d) x = U κ t x / exp (κ * d) ^ 2 ∧
    V κ (t + 2 * d) x = exp (κ * d) ^ 2 * V κ t x := by
  constructor
  · unfold U; rw [← exp_natCast_mul, neg_div, ← exp_sub]; congr 2; push_cast; ring
  · unfold V; rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring

/-- A visszhang-szabály: k² = 1 + k, k > 0, pontosan k = φ. -/
theorem echo_rule {k : ℝ} (hk : 0 < k) : k ^ 2 = 1 + k ↔ k = goldenRatio := by
  constructor
  · intro h
    have hs := goldenRatio_sq
    have hp := goldenRatio_pos
    have e : (k - goldenRatio) * (k + goldenRatio - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with h1 | h1
    · linarith
    · have := one_lt_goldenRatio; linarith
  · rintro rfl; rw [goldenRatio_sq]; ring

/-- **6. tétel (kint).** Az oda-vissza út pontosan akkor két Fibonacci-lépés (ψ²U, φ²V),
ha egy út ideje ln φ/κ; és pontosan akkor, ha a szorzó teljesíti a k² = 1 + k szabályt. -/
theorem outside_clock {κ d : ℝ} (hκ : 0 < κ) (t x : ℝ) :
    ((U κ (t + 2 * d) x = goldenConj ^ 2 * U κ t x ∧
      V κ (t + 2 * d) x = goldenRatio ^ 2 * V κ t x) ↔ d = log goldenRatio / κ) ∧
    (exp (κ * d) ^ 2 = 1 + exp (κ * d) ↔ d = log goldenRatio / κ) := by
  have hp := goldenRatio_pos
  have key : exp (κ * d) = goldenRatio ↔ d = log goldenRatio / κ := by
    rw [eq_div_iff hκ.ne', ← exp_eq_exp (x := d * κ), exp_log hp, mul_comm]
  have hV : V κ t x ≠ 0 := (exp_pos _).ne'
  have conj_sq : goldenConj ^ 2 = (goldenRatio ^ 2)⁻¹ :=
    HorizonStep.conj_pow_even 2 (by decide)
  obtain ⟨r1, r2⟩ := round_trip κ t x d
  refine ⟨?_, (echo_rule (exp_pos _)).trans key⟩
  rw [← key, r1, r2]
  constructor
  · rintro ⟨-, h⟩
    have := mul_right_cancel₀ hV h
    exact (pow_left_inj₀ (exp_pos _).le hp.le two_ne_zero).mp this
  · intro h
    rw [h, conj_sq]
    exact ⟨by rw [div_eq_inv_mul], rfl⟩

/-! ### 2. A tükör megőrzi a fényutat -/

/-- Ha s₁, s₂ a tükre r₁-nek, r₂-nek (K(s) = −K(r)), akkor a K-arány, tehát k² = e^(2κΔr_*), ugyanaz. -/
theorem mirror_keeps_light {K : ℝ → ℝ} {r₁ r₂ s₁ s₂ : ℝ} (h₁ : K s₁ = -K r₁) (h₂ : K s₂ = -K r₂) :
    K s₂ / K s₁ = K r₂ / K r₁ := by rw [h₁, h₂, neg_div_neg_eq]

/-- U ↦ −U: a nyugvó gömb (UV = −c) és a belső pillanat (UV = c), illetve a külső pillanat (V = −mU)
és a belső szabad megfigyelő (V = mU) helyet cserél; a fénysugarak fénysugarak maradnak. -/
theorem mirror_swaps (u v c m : ℝ) :
    (u * v = -c ↔ -u * v = c) ∧ (v = -m * u ↔ v = m * -u) := by
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ### 3. Bent: két szabadon mozgó megfigyelő (V/U = 1 és V/U = k²) -/

/-- Az n-edik érkezés: páros n az első, páratlan n a második megfigyelőnél. -/
noncomputable def E (T k : ℝ) : ℕ → ℝ × ℝ
  | 0 => (T, T)
  | n + 1 => if Even n then ((E T k n).1, k ^ 2 * (E T k n).1) else ((E T k n).2, (E T k n).2)

lemma E_closed (T k : ℝ) (m : ℕ) :
    E T k (2 * m) = (T * k ^ (2 * m), T * k ^ (2 * m)) ∧
    E T k (2 * m + 1) = (T * k ^ (2 * m), T * k ^ (2 * m + 2)) := by
  induction m with
  | zero => simp [E]; ring
  | succ m ih =>
    have h1 : E T k (2 * (m + 1)) = (T * k ^ (2 * (m + 1)), T * k ^ (2 * (m + 1))) := by
      have : ¬ Even (2 * m + 1) := by simp
      show E T k (2 * m + 1 + 1) = _
      rw [E, ite_eq_right this, ih.2]; rfl
    refine ⟨h1, ?_⟩
    have : Even (2 * (m + 1)) := by simp
    rw [E, ite_eq_left this, h1]
    simp only [Prod.mk.injEq, true_and]; ring

/-- Minden fényúton az egyik fénykoordináta változatlan: valóban fénysugár. -/
theorem inside_light (T k : ℝ) (n : ℕ) :
    (E T k (n + 1)).1 = (E T k n).1 ∨ (E T k (n + 1)).2 = (E T k n).2 := by
  by_cases h : Even n
  · left; simp [E, h]
  · right; simp [E, h]

/-- **7. tétel (bent), a.** Minden érkezéskor UV = T²·k^(2n): fényutanként ugyanaz a k², mint kint. -/
theorem inside_product (T k : ℝ) (n : ℕ) :
    (E T k n).1 * (E T k n).2 = T ^ 2 * k ^ (2 * n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [(E_closed T k m).1]; ring
  · rw [(E_closed T k m).2]; ring

/-- 7.b: a √(UV) óraállás T·kⁿ; és a „következő = az előző kettő összege” pontosan k = φ. -/
theorem inside_rule {T k : ℝ} (hT : 0 < T) (hk : 0 < k) :
    (∀ n : ℕ, T * k ^ (n + 2) = T * k ^ (n + 1) + T * k ^ n) ↔ k = goldenRatio := by
  rw [← echo_rule hk]
  constructor
  · intro h
    have := h 0
    have e : T * k ^ 2 = T * (1 + k) := by simpa [mul_add, add_comm] using this
    exact mul_left_cancel₀ hT.ne' e
  · intro h n
    have : k ^ (n + 2) = k ^ n * k ^ 2 := by ring
    rw [this, h]; ring

/-- 7.c, Schwarzschild: csak véges sok érkezés fér a szingularitás (UV = 1) elé. -/
theorem inside_finite {T k : ℝ} (hT : 0 < T) (hk : 1 < k) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ (E T k n).1 * (E T k n).2 := by
  have ht : Tendsto (fun n : ℕ => T ^ 2 * (k ^ 2) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by nlinarith : (1 : ℝ) < k ^ 2)).const_mul_atTop (by positivity)
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp ht 1).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [inside_product, pow_mul]
  exact hN n hn

/-- A pontos feltétel: az n-edik érkezés a szingularitás előtt van ⇔ n·ln k < −ln T. -/
theorem inside_count {T k : ℝ} (hT : 0 < T) (hk : 1 < k) (n : ℕ) :
    (E T k n).1 * (E T k n).2 < 1 ↔ n * log k < -log T := by
  have k0 : 0 < k := by linarith
  have e : T ^ 2 * k ^ (2 * n) = (T * k ^ n) ^ 2 := by ring
  have p : 0 < T * k ^ n := by positivity
  rw [inside_product, e, sq_lt_one_iff₀ p.le, ← log_neg_iff p, log_mul hT.ne' (by positivity), log_pow]
  constructor <;> intro h <;> linarith

/-- 7.d, forgó vagy töltött fekete lyuk: minden érkezésnek van sugara a két horizont között. -/
theorem inside_endless {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp)
    {T k : ℝ} (hT : 0 < T) (hk : 0 < k) (n : ℕ) :
    ∃ r, rm < r ∧ r < rp ∧ HorizonStep.KN A rm rp r = (E T k n).1 * (E T k n).2 := by
  have hc : 0 < (E T k n).1 * (E T k n).2 := by rw [inside_product]; positivity
  set c := (E T k n).1 * (E T k n).2 with hcdef
  have top := HorizonStep.KN_top hA h0 h1
  have ev := (tendsto_atTop.mp top c).and
    (Ioo_mem_nhdsGT h1 : ∀ᶠ r in 𝓝[>] rm, r ∈ Set.Ioo rm rp)
  obtain ⟨q, hq, hq1, hq2⟩ := ev.exists
  have cont : ContinuousOn (HorizonStep.KN A rm rp) (Set.Icc q rp) := fun r hr =>
    (HorizonStep.KN_deriv hA h0 h1 (lt_of_lt_of_le hq1 hr.1)).continuousAt.continuousWithinAt
  have hz : HorizonStep.KN A rm rp rp = 0 := by simp [HorizonStep.KN]
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc' hq2.le cont ⟨by rw [hz]; exact hc.le, hq⟩
  refine ⟨r, lt_of_lt_of_le hq1 hr.1, lt_of_le_of_ne hr.2 ?_, e⟩
  rintro rfl
  rw [hz] at e; exact hc.ne e

/-! ### 4. A lépés és a visszhangköz: fordított arány a Hawking-periódus körül -/

/-- A lépés ideje (rapiditás s). -/
noncomputable def step (κ s : ℝ) : ℝ := s / κ
/-- A Hawking-periódus (ħ = k_B = 1). -/
noncomputable def hawking (κ : ℝ) : ℝ := 2 * π / κ
/-- A visszhangköz, ha a terület α = 4s' Planck-egységnyi adagokban változik: Δω = κα/(8π), köz = 2π/Δω. -/
noncomputable def gap (κ s' : ℝ) : ℝ := 2 * π / (κ * (4 * s') / (8 * π))

/-- **8. tétel.** (lépés)·(visszhangköz) = (Hawking-periódus)² pontosan akkor, ha a pontonkénti
entrópia (s' = α/4) egyenlő a lépés rapiditásával (s). -/
theorem reciprocal_iff {κ s s' : ℝ} (hκ : 0 < κ) (hs' : 0 < s') :
    step κ s * gap κ s' = hawking κ ^ 2 ↔ s = s' := by
  have hπ := pi_pos
  have e : step κ s * gap κ s' = s / s' * hawking κ ^ 2 := by
    unfold step gap hawking; field_simp; ring
  have hh : hawking κ ^ 2 ≠ 0 := by unfold hawking; positivity
  rw [e]
  constructor
  · intro h
    have : s / s' = 1 := mul_right_cancel₀ hh (by rw [h, one_mul])
    rwa [div_eq_one_iff_eq hs'.ne'] at this
  · rintro rfl; rw [div_self hs'.ne', one_mul]

/-- Ugyanaz a szám kétszer: köz/periódus = periódus/lépés = 2π/s. -/
theorem same_number {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    gap κ s / hawking κ = 2 * π / s ∧ hawking κ / step κ s = 2 * π / s := by
  have hπ := pi_pos
  constructor
  · unfold gap hawking; field_simp; ring
  · unfold hawking step; field_simp

/-- A visszhangköz fényutakban: (2π/s)². -/
theorem gap_in_steps {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    gap κ s / step κ s = (2 * π / s) ^ 2 := by
  have hπ := pi_pos
  unfold gap step; field_simp; ring

end FenyOra

#print axioms FenyOra.outside_clock
#print axioms FenyOra.inside_product
#print axioms FenyOra.inside_rule
#print axioms FenyOra.inside_count
#print axioms FenyOra.inside_endless
#print axioms FenyOra.reciprocal_iff
