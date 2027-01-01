/-
  Peldanyszam.lean
  Hány példány ül a horizonton? A C jelölt: a pontok száma egy fordulat számainak darabszáma, F(m−1).
  C1: a két oldal azonos ütemben nő. C2: az arány soha nem lehet pontosan 1, ha J algebrai (pl. fél-egész).
  A C2 a Gelfond–Schneider-tételre épül. Az ismert tétel (1934), de a Mathlibben nincs meg, ezért itt
  KIMONDOTT FELTEVÉS (`GelfondSchneider`), nem bizonyított lépés.
  Kérdés: Molnár Gábor. Levezetés és formalizálás: Opus (Claude, Anthropic).
-/
import Mathlib

namespace Peldany

open Real Filter Topology

/-- A Gelfond–Schneider-tétel állítása (ismert, 1934): a ≠ 0, 1 algebrai, b algebrai és nem racionális,
akkor a^b nem algebrai. -/
def GelfondSchneider : Prop :=
  ∀ a b : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 → (∀ q : ℚ, b ≠ (q : ℂ)) →
    ¬ IsAlgebraic ℚ (a ^ b)

lemma real_alg {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) := h.algebraMap (A := ℂ)

/-- Következmény: e^(π·a) nem algebrai, ha a ≠ 0 valós algebrai. -/
theorem exp_pi_mul (GS : GelfondSchneider) {a : ℝ} (ha : IsAlgebraic ℚ a) (h0 : a ≠ 0) :
    ¬ IsAlgebraic ℚ (Complex.exp ((π * a : ℝ) : ℂ)) := by
  have hI : IsAlgebraic ℚ Complex.I := (Complex.isIntegral_I ℚ).isAlgebraic
  have hb : IsAlgebraic ℚ (-Complex.I * (a : ℂ)) := hI.neg.mul (real_alg ha)
  have key := GS (-1) (-Complex.I * (a : ℂ)) (isAlgebraic_one.neg) hb (by norm_num) (by norm_num) (by
    intro q hq
    have := congrArg Complex.im hq
    simp at this
    exact h0 this)
  have e : (-1 : ℂ) ^ (-Complex.I * (a : ℂ)) = Complex.exp ((π * a : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    congr 1
    push_cast
    linear_combination (-(π : ℂ) * a) * Complex.I_mul_I
  rwa [e] at key

/-- **Logaritmus és π nem találkozik:** algebrai d > 0 logaritmusa soha nem π-szer (nem nulla) algebrai szám. -/
theorem log_ne_pi (GS : GelfondSchneider) {d a : ℝ} (hd : 0 < d) (da : IsAlgebraic ℚ d)
    (ha : IsAlgebraic ℚ a) (h0 : a ≠ 0) : log d ≠ π * a := by
  intro h
  apply exp_pi_mul GS ha h0
  rw [← h, ← Complex.ofReal_exp, exp_log hd]
  exact real_alg da

lemma gold_alg : IsAlgebraic ℚ goldenRatio := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp [goldenRatio_sq]

/-- **Pontos egyezés soha:** N pont, pontonként ln d, nem adhatja a 2πJφⁿ entrópiát, ha d és J algebrai. -/
theorem no_exact (GS : GelfondSchneider) {d J : ℝ} (hd : 0 < d) (da : IsAlgebraic ℚ d)
    (hJ : 0 < J) (Ja : IsAlgebraic ℚ J) (N n : ℕ) : N * log d ≠ 2 * π * J * goldenRatio ^ n := by
  intro h
  have : log (d ^ N) = π * (2 * J * goldenRatio ^ n) := by rw [log_pow, h]; ring
  refine log_ne_pi GS (pow_pos hd N) (da.pow N) ?_ ?_ this
  · exact (((isAlgebraic_algebraMap (2 : ℚ)).mul Ja).mul (gold_alg.pow n))
  · have := goldenRatio_pos; positivity

/-- **C1: azonos ütem.** Egy fordulat számainak darabszáma és φⁿ hányadosa állandóhoz tart. -/
theorem same_rate (d J : ℝ) (c : ℕ) :
    Tendsto (fun n : ℕ => (Nat.fib (n + c) : ℝ) * log d / (2 * π * J * goldenRatio ^ n)) atTop
      (𝓝 (goldenRatio ^ c * log d / (√5 * (2 * π * J)))) := by
  have f : Tendsto (fun n : ℕ => (Nat.fib n : ℝ) / goldenRatio ^ n) atTop (𝓝 (1 / √5)) := by
    have hp := goldenRatio_pos
    have r : |goldenConj / goldenRatio| < 1 := by
      rw [abs_div, abs_of_pos hp, div_lt_one hp, abs_of_neg goldenConj_neg]
      linarith [neg_one_lt_goldenConj, one_lt_goldenRatio]
    have t := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one r).const_sub 1).div_const √5
    rw [sub_zero] at t
    refine t.congr fun n => ?_
    rw [coe_fib_eq, div_pow]
    have : goldenRatio ^ n ≠ 0 := pow_ne_zero _ hp.ne'
    field_simp
  have g := (f.comp (tendsto_add_atTop_nat c)).const_mul (goldenRatio ^ c * log d / (2 * π * J))
  have e : goldenRatio ^ c * log d / (2 * π * J) * (1 / √5) = goldenRatio ^ c * log d / (√5 * (2 * π * J)) := by
    rw [div_mul_div_comm, mul_one, mul_comm (2 * π * J)]
  rw [e] at g
  refine g.congr fun n => ?_
  have hp : goldenRatio ^ c ≠ 0 := pow_ne_zero _ goldenRatio_pos.ne'
  simp only [Function.comp, pow_add]
  rw [div_mul_div_comm, mul_comm (goldenRatio ^ n) (goldenRatio ^ c), ← mul_assoc (2 * π * J)]
  rw [show goldenRatio ^ c * log d * (Nat.fib (n + c) : ℝ) = goldenRatio ^ c * (Nat.fib (n + c) * log d) by ring,
    show 2 * π * J * goldenRatio ^ c * goldenRatio ^ n = goldenRatio ^ c * (2 * π * J * goldenRatio ^ n) by ring,
    mul_div_mul_left _ _ hp]

/-- **C2: a határérték soha nem 1**, ha d > 0 és J > 0 algebrai (fél-egész J ilyen). -/
theorem never_one (GS : GelfondSchneider) {d J : ℝ} (hd : 0 < d) (da : IsAlgebraic ℚ d)
    (hJ : 0 < J) (Ja : IsAlgebraic ℚ J) (c : ℕ) :
    goldenRatio ^ c * log d / (√5 * (2 * π * J)) ≠ 1 := by
  intro h
  have s5 : (0 : ℝ) < √5 := by positivity
  have hp := goldenRatio_pos
  have hc : goldenRatio ^ c ≠ 0 := pow_ne_zero _ hp.ne'
  rw [div_eq_one_iff_eq (by have := pi_pos; positivity)] at h
  have a5 : IsAlgebraic ℚ √5 := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    simp
  refine log_ne_pi GS hd da (a := √5 * (2 * J) * (goldenRatio ^ c)⁻¹) ?_ ?_ ?_
  · exact (a5.mul ((isAlgebraic_algebraMap (2 : ℚ)).mul Ja)).mul (gold_alg.pow c).inv
  · have : 0 < goldenRatio ^ c := pow_pos hp c
    positivity
  · field_simp
    linarith

end Peldany

#print axioms Peldany.exp_pi_mul
#print axioms Peldany.log_ne_pi
#print axioms Peldany.no_exact
#print axioms Peldany.same_rate
#print axioms Peldany.never_one
