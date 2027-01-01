/-
  EgySzabalyTagulas.lean
  Egyetlen szabály: előbb lassuló, aztán gyorsuló tágulás. A térfogat a szám négyzete.

  A kérdés: Molnár Gábor („most megvan az exponenciális növekedés, de korábban másnak kellett lennie, és nem két darabból”).
  A jelölt (V = y²) és a formalizálás: Opus (Claude, Anthropic), 2026-12-26.
  Ismert: a sík, anyagból és sötét energiából álló világ megoldása, a^(3/2) ∝ sinh. Rokon megfeleltetés: Faraoni és Atieh 2021
  (ott maga az a felel meg a Fibonacci-függvénynek, üres, görbült világban).
  Bemenet az általános relativitás. Nem állítjuk, hogy a világegyetem aranylépésekben tágul.
-/
import Mathlib

namespace EgySzabaly

open Real (goldenRatio)
set_option autoImplicit false

/-- A két irány különbsége: y(t) = (e^(ωt) − e^(−ωt))/2. -/
noncomputable def y (w t : ℝ) : ℝ := Real.sinh (w * t)
/-- A méret: a térfogat a³ = y². -/
noncomputable def a (w t : ℝ) : ℝ := y w t ^ (2 / 3 : ℝ)

lemma y_pos {w t : ℝ} (hw : 0 < w) (ht : 0 < t) : 0 < y w t := Real.sinh_pos_iff.mpr (mul_pos hw ht)

/-- A térfogat pontosan y². -/
theorem terfogat {w t : ℝ} (hw : 0 < w) (ht : 0 < t) : a w t ^ 3 = y w t ^ 2 := by
  have p := (y_pos hw ht).le
  unfold a
  rw [← Real.rpow_natCast, ← Real.rpow_mul p, ← Real.rpow_natCast]; norm_num

lemma dy (w t : ℝ) : HasDerivAt (y w) (w * Real.cosh (w * t)) t := by
  have h : HasDerivAt (fun t => w * t) w t := by simpa using (hasDerivAt_id t).const_mul w
  have := (Real.hasDerivAt_sinh (w * t)).comp t h
  rw [mul_comm]; exact this

/-- **A két irány egyetlen szabálya és az invariáns:** a sebesség négyzete mínusz ω²y² mindig ugyanannyi. -/
theorem invarians (w t : ℝ) : (w * Real.cosh (w * t)) ^ 2 - w ^ 2 * y w t ^ 2 = w ^ 2 := by
  unfold y; nlinarith [Real.cosh_sq (w * t)]

/-- A tágulás sebessége. -/
noncomputable def v (w t : ℝ) : ℝ := 2 / 3 * w * (y w t ^ (-1 / 3 : ℝ) * Real.cosh (w * t))

theorem a_deriv {w t : ℝ} (hw : 0 < w) (ht : 0 < t) : HasDerivAt (a w) (v w t) t := by
  have := (dy w t).rpow_const (p := 2 / 3) (Or.inl (y_pos hw ht).ne')
  have e : v w t = w * Real.cosh (w * t) * (2 / 3) * y w t ^ (2 / 3 - 1 : ℝ) := by
    unfold v; rw [show (2 / 3 - 1 : ℝ) = -1 / 3 by norm_num]; ring
  rw [e]; exact this

/-- **A Friedmann-egyenlet az invariáns:** H² = (4ω²/9)·(1 + 1/a³). Az állandó tag a sötét energia, az 1/a³ az anyag. -/
theorem friedmann {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    (v w t / a w t) ^ 2 = 4 * w ^ 2 / 9 * (1 + 1 / a w t ^ 3) := by
  have p := y_pos hw ht
  have q : y w t ^ (-1 / 3 : ℝ) = a w t / y w t := by
    unfold a
    nth_rw 3 [← Real.rpow_one (y w t)]
    rw [← Real.rpow_sub p]; norm_num
  have a0 : a w t ≠ 0 := (Real.rpow_pos_of_pos p _).ne'
  have i : Real.cosh (w * t) ^ 2 = 1 + y w t ^ 2 := by unfold y; rw [Real.cosh_sq]; ring
  rw [terfogat hw ht]; unfold v; rw [q]
  have : 2 / 3 * w * (a w t / y w t * Real.cosh (w * t)) / a w t = 2 / 3 * w * Real.cosh (w * t) / y w t := by
    field_simp
  rw [this, div_pow, mul_pow, i]
  field_simp
  ring

/-- A gyorsulás. -/
theorem gyorsulas {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    HasDerivAt (v w) (2 / 9 * w ^ 2 * y w t ^ (-4 / 3 : ℝ) * (2 * y w t ^ 2 - 1)) t := by
  have p := y_pos hw ht
  have h1 := (dy w t).rpow_const (p := -1 / 3) (Or.inl p.ne')
  have h : HasDerivAt (fun t => w * t) w t := by simpa using (hasDerivAt_id t).const_mul w
  have h2 := (Real.hasDerivAt_cosh (w * t)).comp t h
  have D := (h1.mul h2).const_mul (2 / 3 * w)
  have e : y w t ^ (-1 / 3 : ℝ) = y w t ^ (-4 / 3 : ℝ) * y w t := by
    nth_rw 3 [← Real.rpow_one (y w t)]
    rw [← Real.rpow_add p]; norm_num
  have i : Real.cosh (w * t) ^ 2 = 1 + y w t ^ 2 := by unfold y; rw [Real.cosh_sq]; ring
  have E : 2 / 9 * w ^ 2 * y w t ^ (-4 / 3 : ℝ) * (2 * y w t ^ 2 - 1)
      = 2 / 3 * w * (w * Real.cosh (w * t) * (-1 / 3) * y w t ^ (-1 / 3 - 1 : ℝ) * Real.cosh (w * t)
        + y w t ^ (-1 / 3 : ℝ) * (Real.sinh (w * t) * w)) := by
    rw [show (-1 / 3 - 1 : ℝ) = -4 / 3 by norm_num, e, show Real.sinh (w * t) = y w t from rfl]
    linear_combination (2 / 9 * w ^ 2 * y w t ^ (-4 / 3 : ℝ)) * i
  rw [E]; exact D

/-- **Előbb lassul, aztán gyorsul, egyetlen fordulóval:** ott, ahol y² = 1/2. -/
theorem egy_fordulo {w : ℝ} (hw : 0 < w) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, 0 < t → t < T → deriv (v w) t < 0) ∧ (∀ t, T < t → 0 < deriv (v w) t) := by
  refine ⟨Real.arsinh √(1 / 2) / w, div_pos (Real.arsinh_pos_iff.mpr (by positivity)) hw, ?_, ?_⟩
  all_goals have r := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · intro t ht h
    rw [(gyorsulas hw ht).deriv]
    have p := y_pos hw ht
    have : y w t < √(1 / 2) := by
      rw [lt_div_iff₀ hw, mul_comm] at h
      have := Real.sinh_lt_sinh.mpr h
      rwa [Real.sinh_arsinh] at this
    have q := Real.rpow_pos_of_pos p (-4 / 3)
    have : 2 * y w t ^ 2 - 1 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) this
  · intro t h
    have ht : 0 < t := lt_trans (div_pos (Real.arsinh_pos_iff.mpr (by positivity)) hw) h
    rw [(gyorsulas hw ht).deriv]
    have p := y_pos hw ht
    have : √(1 / 2) < y w t := by
      rw [div_lt_iff₀ hw, mul_comm] at h
      have := Real.sinh_lt_sinh.mpr h
      rwa [Real.sinh_arsinh] at this
    have q := Real.rpow_pos_of_pos p (-4 / 3)
    have s0 : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
    have : 0 < 2 * y w t ^ 2 - 1 := by nlinarith
    positivity

/-- **A Fibonacci-számok:** egyenlő, két aranylépésnyi időközökben a térfogat F(2n)² szerint nő (5/4-es egységben). -/
theorem fibonacci (n : ℕ) : Real.sinh (2 * n * Real.log goldenRatio) ^ 2 = 5 / 4 * (Nat.fib (2 * n) : ℝ) ^ 2 := by
  have p := Real.goldenRatio_pos
  have e1 : Real.exp (2 * n * Real.log goldenRatio) = goldenRatio ^ (2 * n) := by
    rw [show 2 * (n : ℝ) * Real.log goldenRatio = ((2 * n : ℕ) : ℝ) * Real.log goldenRatio by push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos p _)]
  have e2 : Real.exp (-(2 * n * Real.log goldenRatio)) = Real.goldenConj ^ (2 * n) := by
    rw [Real.exp_neg, e1, ← inv_pow, Real.inv_goldenRatio, pow_mul, pow_mul, neg_sq]
  have s5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 : (√5 : ℝ) ≠ 0 := by positivity
  have b : (Nat.fib (2 * n) : ℝ) = (goldenRatio ^ (2 * n) - Real.goldenConj ^ (2 * n)) / √5 := Real.coe_fib_eq (2 * n)
  rw [Real.sinh_eq, e1, e2, b]
  generalize goldenRatio ^ (2 * n) - Real.goldenConj ^ (2 * n) = x
  rw [div_pow, div_pow, s5]; ring

/-- **Ellenpróba:** bármilyen egyenlő időközzel ugyanilyen alakú, kéttagú szabály jön ki. A tágulás nem választja a φ-t. -/
theorem barmilyen_lepes (w t d : ℝ) : y w (t + 2 * d) = 2 * Real.cosh (w * d) * y w (t + d) - y w t := by
  unfold y
  rw [show w * (t + 2 * d) = w * (t + d) + w * d by ring, show w * t = w * (t + d) - w * d by ring,
    Real.sinh_add, Real.sinh_sub]; ring

/-- A sötét energia aránya: y²/(1+y²) = tanh²(ωt), vagyis (v/c)² annál a sebességnél, amelynek rapiditása ωt.
Egy aranylépésnél 1/5: ez a fényóra sebességének négyzete, (1/√5)². -/
theorem arany_arany : Real.tanh (Real.log goldenRatio) ^ 2 = 1 / 5 := by
  have p := Real.goldenRatio_pos
  have g := Real.goldenRatio_sq
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log p]
  have i : goldenRatio⁻¹ = goldenRatio - 1 := by
    exact inv_eq_of_mul_eq_one_right (by nlinarith)
  rw [i]
  have : (goldenRatio + (goldenRatio - 1)) ^ 2 = 5 := by nlinarith
  rw [show (goldenRatio - (goldenRatio - 1)) / 2 / ((goldenRatio + (goldenRatio - 1)) / 2)
    = 1 / (goldenRatio + (goldenRatio - 1)) by
      have : goldenRatio + (goldenRatio - 1) ≠ 0 := by intro h; rw [h] at this; norm_num at this
      field_simp; ring, div_pow, this]; norm_num

end EgySzabaly

#print axioms EgySzabaly.terfogat
#print axioms EgySzabaly.invarians
#print axioms EgySzabaly.a_deriv
#print axioms EgySzabaly.friedmann
#print axioms EgySzabaly.gyorsulas
#print axioms EgySzabaly.egy_fordulo
#print axioms EgySzabaly.fibonacci
#print axioms EgySzabaly.barmilyen_lepes
#print axioms EgySzabaly.arany_arany
