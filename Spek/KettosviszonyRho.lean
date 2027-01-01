/-
  KettosviszonyRho.lean
  A kétindexes ütközéscsalád határpontjai: ρₓ minden x ≥ 1-re egyetlen, és a −1/2 két oldalán váltakozik.

  fₓ(t) = 1 + 2t − t^(x+1)(1 + t + t²)  (ugyanaz, mint `KettosviszonyKetindexes.f`).
  `rho_unique_parity`: minden x ≥ 1-re pontosan egy ρ ∈ (−1, 0) van, amelyre fₓ(ρ) = 0;
  páratlan x-re −1/2 < ρ, páros x-re ρ < −1/2.

  Bizonyítás (ChatGPT, GPT-6, 2026-12-16; Opus egyszerűsítése a páros esetben), s = −t:
  * páratlan x (x+1 páros): 1 − 2s = s^(x+1)·B(s), B = 1 − s + s² > 0; két gyök a < b esetén
    (1 − 2a)B(b) − (1 − 2b)B(a) = (b − a)(1 + a + b − 2ab) > 0 ellentmond a^(x+1) < b^(x+1)-nek.
  * páros x: 1 − 2s + s^(x+1)B(s) = (1 − s)·q(s), q(s) = 1 − s^(x+2) − s·Σ_{k<x} s^k,
    és q szigorúan csökken s > 0-ra (a ChatGPT-féle konvexitás helyett).
  * létezés: köztes érték tétele a [0, 1/2], ill. az [1/2, 1] sávon.
  Az aszimptotika, ρₓ + 1/2 ~ (3/8)(−1/2)^(x+1), nincs formalizálva (kézi bizonyítás és számolás).

  Fordítás: `lake env lean KettosviszonyRho.lean` (csak `import Mathlib`).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R15, 2026-12-17. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

open Finset

namespace KettosviszonyRho

/-- fₓ(t) = 1 + 2t − t^(x+1)(1 + t + t²). -/
def f (x : ℕ) (t : ℝ) : ℝ := 1 + 2 * t - t ^ (x + 1) * (1 + t + t ^ 2)

/-- B(s) = 1 − s + s² > 0. -/
lemma B_pos (s : ℝ) : 0 < 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]

/-- Páratlan x: két gyök nincs. -/
lemma odd_no_two {m : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hra : 1 - 2 * a = a ^ m * (1 - a + a ^ 2)) (hrb : 1 - 2 * b = b ^ m * (1 - b + b ^ 2)) :
    False := by
  have hBa := B_pos a
  have hBb := B_pos b
  have hpow : a ^ m ≤ b ^ m := pow_le_pow_left₀ ha.le hab.le m
  have key : 0 < (1 - 2 * a) * (1 - b + b ^ 2) - (1 - 2 * b) * (1 - a + a ^ 2) := by
    have e : (1 - 2 * a) * (1 - b + b ^ 2) - (1 - 2 * b) * (1 - a + a ^ 2) =
        (b - a) * (1 + a + b - 2 * a * b) := by ring
    rw [e]
    apply mul_pos (by linarith)
    nlinarith [mul_pos ha (by linarith : (0:ℝ) < 1 - b)]
  rw [hra, hrb] at key
  have e2 : a ^ m * (1 - a + a ^ 2) * (1 - b + b ^ 2) - b ^ m * (1 - b + b ^ 2) * (1 - a + a ^ 2)
      = (a ^ m - b ^ m) * ((1 - a + a ^ 2) * (1 - b + b ^ 2)) := by ring
  rw [e2] at key
  have : (a ^ m - b ^ m) * ((1 - a + a ^ 2) * (1 - b + b ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hBa hBb).le
  linarith

/-- Páros x: q(s) = 1 − s^(x+2) − s·Σ_{k<x} s^k. -/
noncomputable def q (x : ℕ) (s : ℝ) : ℝ := 1 - s ^ (x + 2) - s * ∑ k ∈ range x, s ^ k

lemma q_factor (x : ℕ) (s : ℝ) :
    1 - 2 * s + s ^ (x + 1) * (1 - s + s ^ 2) = (1 - s) * q x s := by
  have hg := geom_sum_mul s x
  unfold q
  linear_combination (-s) * hg

lemma q_strict {x : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) : q x b < q x a := by
  unfold q
  have h1 : a ^ (x + 2) < b ^ (x + 2) := pow_lt_pow_left₀ hab ha.le (by omega)
  have hS : ∑ k ∈ range x, a ^ k ≤ ∑ k ∈ range x, b ^ k :=
    sum_le_sum fun k _ => pow_le_pow_left₀ ha.le hab.le k
  have hS0 : 0 ≤ ∑ k ∈ range x, a ^ k := sum_nonneg fun k _ => (pow_pos ha k).le
  have h2 : a * ∑ k ∈ range x, a ^ k ≤ b * ∑ k ∈ range x, b ^ k :=
    mul_le_mul hab.le hS hS0 (by linarith)
  linarith

lemma q_cont (x : ℕ) (S : Set ℝ) : ContinuousOn (q x) S := by
  have hs : Continuous (fun s : ℝ => ∑ k ∈ range x, s ^ k) :=
    continuous_finsetSum _ fun k _ => continuous_pow k
  have h : Continuous (fun s : ℝ => 1 - s ^ (x + 2) - s * ∑ k ∈ range x, s ^ k) :=
    ((continuous_const).sub (continuous_pow (x + 2))).sub (continuous_id.mul hs)
  exact h.continuousOn

lemma q_one (x : ℕ) : q x 1 = -(x : ℝ) := by
  unfold q
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]
  ring

/-- fₓ(−s) a két paritásra. -/
lemma f_neg_odd {x : ℕ} (hx : Odd x) (s : ℝ) :
    f x (-s) = (1 - 2 * s) - s ^ (x + 1) * (1 - s + s ^ 2) := by
  have he : Even (x + 1) := hx.add_one
  unfold f; rw [he.neg_pow]; ring

lemma f_neg_even {x : ℕ} (hx : Even x) (s : ℝ) :
    f x (-s) = 1 - 2 * s + s ^ (x + 1) * (1 - s + s ^ 2) := by
  have ho : Odd (x + 1) := hx.add_one
  unfold f; rw [ho.neg_pow]; ring

/-- **ρₓ egyértelmű, és a −1/2 két oldalán váltakozik.** -/
theorem rho_unique_parity {x : ℕ} (hx : 1 ≤ x) :
    ∃ ρ : ℝ, (-1 < ρ ∧ ρ < 0 ∧ f x ρ = 0) ∧
      (∀ t : ℝ, -1 < t → t < 0 → f x t = 0 → t = ρ) ∧
      (Odd x → -1 / 2 < ρ) ∧ (Even x → ρ < -1 / 2) := by
  rcases Nat.even_or_odd x with he | ho
  · -- páros x: s ∈ (1/2, 1)
    have hq12 : 0 < q x (1 / 2) := by
      have e := q_factor x (1 / 2)
      have hp : 0 < (1 / 2 : ℝ) ^ (x + 1) * (1 - 1 / 2 + (1 / 2) ^ 2) := by positivity
      nlinarith
    have hq1 : q x 1 < 0 := by
      rw [q_one]; have : (1 : ℝ) ≤ x := by exact_mod_cast hx
      linarith
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (q_cont x _) (⟨hq1.le, hq12.le⟩ : (0 : ℝ) ∈ Set.Icc (q x 1) (q x (1 / 2)))
    have hs1 : s < 1 := by
      rcases eq_or_lt_of_le h2 with e | e
      · rw [e] at hs; linarith
      · exact e
    have hs2 : 1 / 2 < s := by
      rcases eq_or_lt_of_le h1 with e | e
      · rw [← e] at hs; linarith
      · exact e
    have froot : ∀ r : ℝ, f x (-r) = (1 - r) * q x r := fun r => by
      rw [f_neg_even he, q_factor]
    refine ⟨-s, ⟨by linarith, by linarith, by rw [froot, hs, mul_zero]⟩, ?_, ?_, ?_⟩
    · intro t ht1 ht0 hf
      have hr : q x (-t) = 0 := by
        have := froot (-t); rw [neg_neg, hf] at this
        rcases mul_eq_zero.mp this.symm with h | h
        · linarith
        · exact h
      rcases lt_trichotomy (-t) s with hl | hq | hg
      · have := q_strict (x := x) (by linarith) hl; linarith
      · linarith
      · have := q_strict (x := x) (by linarith) hg; linarith
    · intro hodd; exact absurd he (Nat.not_even_iff_odd.mpr hodd)
    · intro _; linarith
  · -- páratlan x: s ∈ (0, 1/2)
    set g : ℝ → ℝ := fun s => (1 - 2 * s) - s ^ (x + 1) * (1 - s + s ^ 2) with hg
    have gc : ContinuousOn g (Set.Icc 0 (1 / 2)) := by rw [hg]; fun_prop
    have g0 : 0 < g 0 := by simp [hg]
    have g12 : g (1 / 2) < 0 := by
      simp only [hg]
      have : 0 < (1 / 2 : ℝ) ^ (x + 1) * (1 - 1 / 2 + (1 / 2) ^ 2) := by positivity
      linarith
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) gc
      (⟨g12.le, g0.le⟩ : (0 : ℝ) ∈ Set.Icc (g (1 / 2)) (g 0))
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le h1 with e | e
      · rw [← e] at hs; linarith
      · exact e
    have hs12 : s < 1 / 2 := by
      rcases eq_or_lt_of_le h2 with e | e
      · rw [e] at hs; linarith
      · exact e
    have froot : ∀ r : ℝ, f x (-r) = g r := fun r => by rw [f_neg_odd ho]
    refine ⟨-s, ⟨by linarith, by linarith, by rw [froot, hs]⟩, ?_, ?_, ?_⟩
    · intro t ht1 ht0 hf
      have hr : g (-t) = 0 := by rw [← froot, neg_neg, hf]
      have rs : 1 - 2 * s = s ^ (x + 1) * (1 - s + s ^ 2) := by simp only [hg] at hs; linarith
      have rt : 1 - 2 * (-t) = (-t) ^ (x + 1) * (1 - (-t) + (-t) ^ 2) := by
        simp only [hg] at hr; linarith
      rcases lt_trichotomy (-t) s with hl | hq | hgt
      · exact (odd_no_two (by linarith) hl (by linarith) rt rs).elim
      · linarith
      · exact (odd_no_two hs0 hgt (by linarith) rs rt).elim
    · intro _; linarith
    · intro hev; exact absurd hev (Nat.not_even_iff_odd.mpr ho)

end KettosviszonyRho
