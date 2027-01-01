/-
  KristalyOrvenyOsztaly.lean
  Minden szívív sugarai a saját résosztályának gyakoriságából (ChatGPT, GPT-6, 2026-12-17 javasolt tétele;
  Opus formalizálta).

  Az m-edik fordulat (m = n + 2) F(m−1) = F(n+1) száma közül azok, amelyek második Zeckendorf-tagja
  F(i+2) (az első rés g = m − (i+2)), pontosan N = F(i+1) darabot tesznek ki (`KristalyOrvenyOk.first_gap_count`,
  itt `class_count`). Az összeadás-él v = F(m) + u → u szögtérképe:
    x = u/F(m−1),  y = (u − F(i+2))/F(i+1).
  (A) `class_slope`: y(u) − y(u′) = (C/N)·(x(u) − x(u′)), C = F(m−1), N = F(i+1)  — a szögnagyítás pontosan
      az osztály részarányának reciproka, minden véges m-re.
  (B) `class_radii`: p = N/C, k = 1/p esetén az epiciklois-paraméterek b = 1/(1+k) = p/(1+p),
      a = (k−1)/(k+1) = (1−p)/(1+p), a + 2b = 1;
      `class_limit`: rögzített g mellett p → φ^(−g), tehát b_g → 1/(1 + φ^g) = φ^(−g)/(1 + φ^(−g)).
  g = 2-re b = 1/(1+φ²) = a teljes kódsűrűség (`KristalyOrvenySuruseg.lekkerkerker`); g ≥ 3-ra b_g a saját
  osztály gyakoriságából jön, és nem egyenlő a teljes sűrűséggel (`KristalyOrvenyOk.pair_only_first`).
  A burkoló érintése a csúcspontokban (ahol E′ = 0) külön feltételt igényel; ez a megfogalmazás a reguláris
  részívekre szól.

  Fordítás: `lake env lean KristalyOrvenyOsztaly.lean` (csak `import Mathlib`).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R16, 2026-12-17. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

namespace KristalyOrvenyOsztaly

open Real Filter Topology
open scoped goldenRatio

/-- Az osztály mérete: a F(i+2) második tagú számok száma az m = n + 2 fordulaton F(i+1). -/
theorem class_count {i n : ℕ} (h : i + 3 ≤ n + 1) :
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

/-- **(A)** A szögnagyítás az osztály részarányának reciproka: y(u) − y(u′) = (C/N)·(x(u) − x(u′)),
ahol C = F(n+1) a fordulat mérete és N = F(i+1) az osztály mérete (`class_count`). -/
theorem class_slope {i n : ℕ} (h : i + 3 ≤ n + 1) (u u' : ℝ) :
    let C : ℝ := Nat.fib (n + 1)
    let N : ℝ := ((Finset.range (Nat.fib (n + 1))).filter (fun u => Nat.greatestFib u = i + 2)).card
    (u - Nat.fib (i + 2)) / Nat.fib (i + 1) - (u' - Nat.fib (i + 2)) / Nat.fib (i + 1) =
      (C / N) * (u / C - u' / C) := by
  intro C N
  have hN : N = Nat.fib (i + 1) := by simp only [N]; rw [class_count h]
  have hA : (0 : ℝ) < Nat.fib (i + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hC : (0 : ℝ) < C := by simp only [C]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [hN]
  field_simp
  ring

/-- **(B)** A részarány p = N/C és a szögszorzó k = 1/p esetén:
b = 1/(1+k) = p/(1+p), a = (k−1)/(k+1) = (1−p)/(1+p), a + 2b = 1. -/
theorem class_radii {p : ℝ} (hp : 0 < p) :
    1 / (1 + 1 / p) = p / (1 + p) ∧
    (1 / p - 1) / (1 / p + 1) = (1 - p) / (1 + p) ∧
    (1 - p) / (1 + p) + 2 * (p / (1 + p)) = 1 := by
  have h1 : (0 : ℝ) < 1 + p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp
  · field_simp; ring

/-- **(B), határ.** Rögzített g mellett a részarány F(N)/F(N+g) → φ^(−g), így a gördülőkör
p/(1+p) → φ^(−g)/(1 + φ^(−g)) = 1/(1 + φ^g). -/
theorem class_limit (g : ℕ) :
    Tendsto (fun N : ℕ => ((Nat.fib N : ℝ) / Nat.fib (N + g)) / (1 + (Nat.fib N : ℝ) / Nat.fib (N + g)))
      atTop (𝓝 (1 / (1 + φ ^ g))) := by
  -- a részarány határértéke (ugyanaz, mint `KristalyOrvenyOk.first_gap_limit`)
  have hp : Tendsto (fun N : ℕ => (Nat.fib N : ℝ) / Nat.fib (N + g)) atTop (𝓝 (φ⁻¹ ^ g)) := by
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
  have hq : (0 : ℝ) < φ⁻¹ ^ g := pow_pos (inv_pos.mpr goldenRatio_pos) g
  have hlim := hp.div ((tendsto_const_nhds (x := (1 : ℝ))).add hp) (by positivity)
  have e : φ⁻¹ ^ g / (1 + φ⁻¹ ^ g) = 1 / (1 + φ ^ g) := by
    have hφ : (0 : ℝ) < φ ^ g := pow_pos goldenRatio_pos g
    rw [inv_pow]
    field_simp
    ring
  rw [← e]
  exact hlim

/-- g = 2: a gördülőkör 1/(1 + φ²), a teljes kódsűrűség határértéke. -/
theorem class_two : (1 : ℝ) / (1 + φ ^ 2) = 1 / (φ ^ 2 + 1) := by ring

end KristalyOrvenyOsztaly

#print axioms KristalyOrvenyOsztaly.class_count
#print axioms KristalyOrvenyOsztaly.class_slope
#print axioms KristalyOrvenyOsztaly.class_radii
#print axioms KristalyOrvenyOsztaly.class_limit
