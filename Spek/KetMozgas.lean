/-
A forgó fekete lyuk két horizontja: a két mozgás és a két invariáns.
A kérdés („a legkisebbek összeolvadását, meg a legnagyobbakét, és a kettő közti különbségből kiszámolni, hogy mi az
invariáns”; „a két irány szorzatának is meg kell, hogy maradjon”): Molnár Gábor. Kimondás, formalizálás: Opus (Claude,
Anthropic), 2026. december 27.

BEMENET: a Kerr-lyuk két horizontjának entrópiája, S± = 2π(M² ± √(M⁴ − J²)), G = c = ħ = 1. A szorzat, (2πJ)², ismert.
-/
import Spek.HorizontSzamlalas

namespace KetMozgas

open Real Horizont
set_option autoImplicit false

variable {M J l : ℝ}

/-- **1. mozgás, a méret:** ha a lyuk λ-szor nagyobb ugyanazzal a forgással (M ↦ λM, J ↦ λ²J), mindkét entrópia
λ²-szeres lesz. -/
theorem meret (hl : 0 < l) : Sp (l * M) (l ^ 2 * J) = l ^ 2 * Sp M J ∧ Sm (l * M) (l ^ 2 * J) = l ^ 2 * Sm M J := by
  have e : √((l * M) ^ 4 - (l ^ 2 * J) ^ 2) = l ^ 2 * √(M ^ 4 - J ^ 2) := by
    rw [show (l * M) ^ 4 - (l ^ 2 * J) ^ 2 = (l ^ 2) ^ 2 * (M ^ 4 - J ^ 2) by ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity)]
  unfold Sp Sm
  rw [e]; constructor <;> ring

/-- Ezért a méret változásakor a két irány **aránya** marad meg. -/
theorem meret_arany (hl : 0 < l) :
    Sp (l * M) (l ^ 2 * J) / Sm (l * M) (l ^ 2 * J) = Sp M J / Sm M J := by
  obtain ⟨h1, h2⟩ := meret (M := M) (J := J) hl
  rw [h1, h2, mul_div_mul_left _ _ (by positivity)]

/-- **2. mozgás, a boost:** ha a tömeg nő, de a perdület nem, a külső nő, a belső csökken, és a **szorzat** marad meg. -/
theorem boost {M' : ℝ} (hJ : 0 < J) (hM : 0 < M) (h : J ≤ M ^ 2) (hh : M < M') :
    Sp M J < Sp M' J ∧ Sm M' J < Sm M J ∧ Sp M J * Sm M J = (2 * π * J) ^ 2 ∧ Sp M' J * Sm M' J = (2 * π * J) ^ 2 := by
  have p := pi_pos
  have s : M ^ 2 < M' ^ 2 := by nlinarith
  have s4 : M ^ 4 < M' ^ 4 := by nlinarith [sq_nonneg M, sq_nonneg M']
  have k : J ^ 2 ≤ M ^ 4 := by nlinarith
  have k' : J ^ 2 ≤ M' ^ 4 := by linarith
  have a := (two_horizons k).2.2.2
  have b := (two_horizons k').2.2.2
  have r : √(M ^ 4 - J ^ 2) ≤ √(M' ^ 4 - J ^ 2) := sqrt_le_sqrt (by linarith)
  have i : Sp M J < Sp M' J := by
    unfold Sp; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have pos : 0 < Sp M J := by unfold Sp; have := sqrt_nonneg (M ^ 4 - J ^ 2); positivity
  refine ⟨i, ?_, a, b⟩
  have q : 0 < (2 * π * J) ^ 2 := by positivity
  have m : 0 < Sm M' J := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (pos.trans i).le (not_lt.1 c)
    linarith
  by_contra c
  have c := not_lt.1 c
  nlinarith [mul_lt_mul_of_pos_right i m, mul_le_mul_of_nonneg_left c pos.le]

/-- **A két mozgás együtt mindent megad:** a szorzat a perdületet, az arány a forgást (a = J/M²) rögzíti,
S₊/S₋ = e^(2η), ahol cosh η = M²/J. -/
theorem ketto_egyutt {e : ℝ} (hJ : 0 < J) (he : 0 ≤ e) (h : M ^ 2 = J * cosh e) :
    Sp M J * Sm M J = (2 * π * J) ^ 2 ∧ Sp M J / Sm M J = exp (2 * e) := by
  obtain ⟨h1, h2⟩ := horizon_boost hJ he h
  have p := pi_pos
  rw [h1, h2]
  constructor
  · have : exp e * exp (-e) = 1 := by rw [← exp_add]; simp
    linear_combination (2 * π * J) ^ 2 * this
  · rw [mul_div_mul_left _ _ (by positivity), ← exp_sub]; congr 1; ring

end KetMozgas

#print axioms KetMozgas.meret
#print axioms KetMozgas.meret_arany
#print axioms KetMozgas.boost
#print axioms KetMozgas.ketto_egyutt
