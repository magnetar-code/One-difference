/-
  KristalyOrvenyOk.lean
  Miért egyezik a kristály kódsűrűsége az első szívív gördülőkörével, és miért csak ott?

  1. Az első rés.  A v = F(m) + u számnál (u < F(m−1)) az első Zeckendorf-rés g = m − j, ahol F(j) a u
     vezető tagja (j = greatestFib u).  `first_gap_count`: a j = i + 2 vezető tagú u-k száma F(i+1),
     vagyis a g rés F(m−g−1)-szer fordul elő a fordulat F(m−1) száma között;
     `first_gap_limit`: F(N)/F(N+g) → φ^(−g)  (a rés határeloszlása geometriai, P(g) = φ^(−g), g ≥ 2).
  2. Az átlagos rés.  `geom_mean`: a g-től induló, r hányadosú geometriai eloszlás átlaga g + r/(1−r).
     `first_gap_total`, `mean_first_gap`: Σ_{g≥2} φ^(−g) = 1, és az átlagos első rés 2 + φ = 1 + φ².
     A kódsűrűség (`KristalyOrvenySuruseg.lekkerkerker`) ennek reciproka: 1/(φ² + 1).
     Az első szívív epicikloisának gördülőköre b = 1/(1 + k), k = φ²: tehát az egyezés oka
     2 + φ = 1 + φ², azaz φ² = φ + 1 — maga a szabály.
  3. A második és a többi szívív.  A d-edik osztály k = φ^(d+1); a természetes kód-oldali pár, a
     legalább g = d + 1 rések átlaga, g + φ (`cond_mean`).  `pair_only_first`: g ≥ 1-re
     g + φ = 1 + φ^g  ⟺  g = 1 vagy g = 2.  A második szívívnek (g = 3) nincs ilyen párja.
  4. A szabálycsalád.  Ha a kódokban az 1-esek legalább G = g + 1 távolságra vannak, a szabály
     λ^G = λ^(G−1) + 1 (λ > 1); az első rés átlaga G + λ^(G−1) (`family_mean`), az első szívív
     (k = λ^G) epicikloisán 1 + λ^G = 2 + λ^(G−1); `family_only_fibonacci`: egyenlők ⟺ G = 2,
     vagyis a Fibonacci-szabály.  (Hogy ezeknél a kódoknál a sűrűség az átlagos rés reciproka,
     itt csak számolt és ismert — Kologlu–Kopp–Miller–Wang 2011 általánosítása —, nincs formalizálva.)

  Fordítás: `lake env lean KristalyOrvenyOk.lean` (csak `import Mathlib`).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R16, 2026-12-17. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

namespace KristalyOrvenyOk

open Real Filter Topology
open scoped goldenRatio

/-! ## 1. Az első rés eloszlása -/

/-- A j = i + 2 vezető tagú u-k (u < F(n+1)) száma F(i+1), ha F(i+3) ≤ F(n+1). -/
theorem first_gap_count {i n : ℕ} (h : i + 3 ≤ n + 1) :
    ((Finset.range (Nat.fib (n + 1))).filter (fun u => Nat.greatestFib u = i + 2)).card =
      Nat.fib (i + 1) := by
  have hmono : Nat.fib (i + 3) ≤ Nat.fib (n + 1) := Nat.fib_mono h
  have e : (Finset.range (Nat.fib (n + 1))).filter (fun u => Nat.greatestFib u = i + 2) =
      Finset.Ico (Nat.fib (i + 2)) (Nat.fib (i + 3)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨-, hu⟩
      refine ⟨Nat.le_greatestFib.mp hu.ge, Nat.greatestFib_lt.mp (by omega)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, le_antisymm ?_ (Nat.le_greatestFib.mpr h1)⟩
      have := Nat.greatestFib_lt.mpr h2
      omega
  rw [e, Nat.card_Ico]
  have : Nat.fib (i + 3) = Nat.fib (i + 1) + Nat.fib (i + 2) := Nat.fib_add_two
  omega

/-- F(N)/F(N+g) → φ^(−g)  (a g rés határgyakorisága). -/
theorem first_gap_limit (g : ℕ) :
    Tendsto (fun N : ℕ => (Nat.fib N : ℝ) / Nat.fib (N + g)) atTop (𝓝 (φ⁻¹ ^ g)) := by
  induction g with
  | zero =>
    simp only [add_zero, pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < Nat.fib N := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rw [div_self this.ne']
  | succ g ih =>
    have hstep : Tendsto (fun N : ℕ => (Nat.fib (N + g) : ℝ) / Nat.fib (N + g + 1)) atTop
        (𝓝 φ⁻¹) := by
      rw [inv_goldenRatio]
      exact tendsto_fib_div_fib_succ_atTop.comp (tendsto_add_atTop_nat g)
    have := ih.mul hstep
    rw [← pow_succ] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < Nat.fib (N + g) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rw [show N + (g + 1) = N + g + 1 by ring]
    field_simp

/-! ## 2. Az átlagos rés -/

/-- A g-től induló, r hányadosú geometriai eloszlás: össztömeg és súlyozott összeg. -/
theorem geom_hasSum (g : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun j : ℕ => r ^ (g + j)) (r ^ g / (1 - r)) ∧
    HasSum (fun j : ℕ => ((g : ℝ) + j) * r ^ (g + j))
      (r ^ g * ((g : ℝ) / (1 - r) + r / (1 - r) ^ 2)) := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hG := hasSum_geometric_of_lt_one h0 h1
  have hC := hasSum_coe_mul_geometric_of_norm_lt_one hn
  constructor
  · have := hG.mul_left (r ^ g)
    convert this using 1
    · funext j; rw [pow_add]
    · rw [div_eq_mul_inv]
  · have := (hG.mul_left ((g : ℝ) * r ^ g)).add (hC.mul_left (r ^ g))
    convert this using 1
    · funext j; rw [pow_add]; ring
    · rw [div_eq_mul_inv]; ring

/-- A g-től induló geometriai eloszlás átlaga g + r/(1−r). -/
theorem geom_mean (g : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hr : 0 < r) :
    (∑' j : ℕ, ((g : ℝ) + j) * r ^ (g + j)) / (∑' j : ℕ, r ^ (g + j)) = g + r / (1 - r) := by
  obtain ⟨hA, hB⟩ := geom_hasSum g h0 h1
  rw [hA.tsum_eq, hB.tsum_eq]
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hrg : (0 : ℝ) < r ^ g := pow_pos hr g
  field_simp

lemma phi_inv_facts : 0 ≤ φ⁻¹ ∧ φ⁻¹ < 1 ∧ 0 < φ⁻¹ ∧ φ⁻¹ / (1 - φ⁻¹) = φ ∧ 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
  have hp := goldenRatio_pos
  have h1 := one_lt_goldenRatio
  have hsq := goldenRatio_sq
  have hne : φ ≠ 0 := hp.ne'
  have hlt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hpos : 0 < φ⁻¹ := inv_pos.mpr hp
  have hm : φ * (φ - 1) = 1 := by linear_combination hsq
  have hinv : φ⁻¹ = φ - 1 := inv_eq_of_mul_eq_one_right hm
  have h2 := goldenRatio_lt_two
  have e2 : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
    rw [hinv]; linear_combination (-1 : ℝ) * hsq
  refine ⟨hpos.le, hlt, hpos, ?_, e2⟩
  rw [hinv, div_eq_iff (by linarith)]
  linear_combination hsq

/-- Σ_{g≥2} φ^(−g) = 1: a rések határeloszlása valószínűség-eloszlás. -/
theorem first_gap_total : ∑' j : ℕ, φ⁻¹ ^ (2 + j) = 1 := by
  obtain ⟨h0, h1, hp, -, e2⟩ := phi_inv_facts
  rw [(geom_hasSum 2 h0 h1).1.tsum_eq, e2, div_self (pow_pos hp 2).ne']

/-- **Az átlagos első rés** 2 + φ = 1 + φ²  (= 1 + k az első szívívnél, k = φ²). -/
theorem mean_first_gap :
    (∑' j : ℕ, ((2 : ℕ) + (j : ℝ)) * φ⁻¹ ^ (2 + j)) / (∑' j : ℕ, φ⁻¹ ^ (2 + j)) = 2 + φ ∧
    (2 : ℝ) + φ = 1 + φ ^ 2 := by
  obtain ⟨h0, h1, hp, hq, -⟩ := phi_inv_facts
  refine ⟨?_, by rw [goldenRatio_sq]; ring⟩
  rw [geom_mean 2 h0 h1 hp, hq]; norm_num

/-! ## 3. A többi szívív: a pár csak az elsőnél van meg -/

/-- A legalább g rések átlaga g + φ. -/
theorem cond_mean (g : ℕ) :
    (∑' j : ℕ, ((g : ℝ) + j) * φ⁻¹ ^ (g + j)) / (∑' j : ℕ, φ⁻¹ ^ (g + j)) = g + φ := by
  obtain ⟨h0, h1, hp, hq, -⟩ := phi_inv_facts
  rw [geom_mean g h0 h1 hp, hq]

/-- **Csak az első szívív:** g ≥ 1-re  g + φ = 1 + φ^g  ⟺  g = 1 ∨ g = 2. -/
theorem pair_only_first (g : ℕ) (hg : 1 ≤ g) :
    (g : ℝ) + φ = 1 + φ ^ g ↔ g = 1 ∨ g = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hb := goldenRatio_mul_fib_succ_add_fib n
  rw [← hb]
  constructor
  · intro h
    -- φ·(F(n+1) − 1) = n − F(n)
    have key : φ * ((Nat.fib (n + 1) : ℝ) - 1) = (n : ℝ) - Nat.fib n := by
      push_cast at h; linarith
    by_cases hF : Nat.fib (n + 1) = 1
    · -- F(n+1) = 1 ⇒ n ≤ 1
      have hn1 : n ≤ 1 := by
        by_contra hc
        have : Nat.fib 3 ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
        rw [hF] at this
        exact absurd this (by decide)
      interval_cases n <;> simp
    · exfalso
      have hne : ((Nat.fib (n + 1) : ℤ) - 1) ≠ 0 := by
        have : Nat.fib (n + 1) ≠ 1 := hF
        omega
      have hφ : φ = (((n : ℤ) - Nat.fib n : ℤ) : ℝ) / (((Nat.fib (n + 1) : ℤ) - 1 : ℤ) : ℝ) := by
        have hne' : ((((Nat.fib (n + 1) : ℤ) - 1 : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hne
        rw [eq_div_iff hne']
        push_cast
        linarith
      exact goldenRatio_irrational.ne_rational _ _ hφ
  · rintro (h | h)
    · obtain rfl : n = 0 := by omega
      simp
    · obtain rfl : n = 1 := by omega
      simp [Nat.fib_add_two]; ring

/-- A második szívív (g = 3): 3 + φ ≠ 1 + φ³. -/
theorem second_arc_no_pair : (3 : ℝ) + φ ≠ 1 + φ ^ 3 := by
  intro h
  have := (pair_only_first 3 (by norm_num)).mp (by exact_mod_cast h)
  omega

/-! ## 4. A szabálycsalád: csak a Fibonacci-szabály -/

/-- Legalább G = g + 1 távolságú kódok, λ^(g+1) = λ^g + 1, λ > 1: az első rés átlaga G + λ^g. -/
theorem family_mean (g : ℕ) {l : ℝ} (hl : 1 < l) (hrule : l ^ (g + 1) = l ^ g + 1) :
    (∑' j : ℕ, (((g + 1 : ℕ) : ℝ) + j) * l⁻¹ ^ ((g + 1) + j)) / (∑' j : ℕ, l⁻¹ ^ ((g + 1) + j)) =
      ((g + 1 : ℕ) : ℝ) + l ^ g := by
  have hp : 0 < l := by linarith
  have h0 : 0 ≤ l⁻¹ := (inv_pos.mpr hp).le
  have h1 : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  rw [geom_mean (g + 1) h0 h1 (inv_pos.mpr hp)]
  congr 1
  -- l⁻¹/(1 − l⁻¹) = 1/(l − 1) = l^g, mert l^g·(l − 1) = 1
  have hlm : l - 1 ≠ 0 := by linarith
  have key : l ^ g * (l - 1) = 1 := by rw [mul_sub, ← pow_succ, hrule]; ring
  have hne1 : 1 - l⁻¹ ≠ 0 := by linarith
  have e : l⁻¹ / (1 - l⁻¹) = 1 / (l - 1) := by
    rw [div_eq_div_iff hne1 hlm]; field_simp
  rw [e, div_eq_iff hlm]
  linear_combination (-1 : ℝ) * key

/-- **Csak a Fibonacci-szabály:** az első rés átlaga (G + λ^(G−1)) pontosan akkor egyenlő az első
szívív epicikloisának 1 + λ^G értékével, ha G = 2. -/
theorem family_only_fibonacci (g : ℕ) {l : ℝ} (hrule : l ^ (g + 1) = l ^ g + 1) :
    ((g + 1 : ℕ) : ℝ) + l ^ g = 1 + l ^ (g + 1) ↔ g + 1 = 2 := by
  rw [hrule]
  constructor
  · intro h
    have : ((g : ℝ)) = 1 := by push_cast at h; linarith
    have hg : g = 1 := by exact_mod_cast this
    omega
  · intro h
    have : g = 1 := by omega
    subst this; norm_num; ring

end KristalyOrvenyOk

#print axioms KristalyOrvenyOk.first_gap_count
#print axioms KristalyOrvenyOk.first_gap_limit
#print axioms KristalyOrvenyOk.mean_first_gap
#print axioms KristalyOrvenyOk.pair_only_first
#print axioms KristalyOrvenyOk.second_arc_no_pair
#print axioms KristalyOrvenyOk.family_mean
#print axioms KristalyOrvenyOk.family_only_fibonacci
