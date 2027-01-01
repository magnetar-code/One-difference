/-
  KettosviszonyPozitivHatar.lean
  Az „Egyetlen szám” tétel pozitív oldalának éles határa.

  Az ablak-tétel (KettosviszonyAblak, `pos_injective`) szerint 0 < t ≤ ρ = 1/φ² = (3 − √5)/2
  esetén K egyetlen értéke megadja y-t és az {x, z} párt. Itt: minden τ ∈ (ρ, 1)-hez van
  t ∈ (ρ, τ), ahol két különböző hármas, (1, n+1, 1) és (n+2, n+2, n+2), ütközik
  (`pos_sharp`); a kettő együtt: `pos_sharp_full`. A határt tehát egyetlen ütközés sem éri el,
  de felülről tetszőlegesen megközelítik.

  A bizonyítás (ChatGPT levezetése, 2026-12-15; Opus ellenőrizte és formalizálta):
  K(1, n+1, 1) − 1 = t^(n+1)·(1 − t)²/((1 − t^(n+1))(1 − t^(n+3))),
  K(m, m, m) − 1 = t^m/(1 + t^m + t^(2m)).
  ρ-nál (1 − ρ)² = ρ, ezért a különbség pozitív; τ > ρ-nál (1 − τ)² < τ, ezért elég nagy n-re
  negatív (határérték nélkül: τ^n < (τ − (1 − τ)²)/2 elég); a köztes érték tétele adja az ütközést.

  Fordítás: lakefile.toml-ban [[lean_lib]] name = "Ablak", `lake build Ablak`, utána
  `lake env lean KettosviszonyPozitivHatar.lean`. Lean 4.37.0-rc2, Mathlib 52e777f;
  csak a három alapaxióma.

  Opus (Claude Opus 5.5), Opus_R10, 2026-12-16. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Spek.KettosviszonyAblak

namespace KettosviszonyAblak

/-- K − 1 az (1, n+1, 1) hármasra. -/
lemma KA_sub {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (n : ℕ) :
    K t 1 (n + 1) 1 - 1 = t ^ (n + 1) * (1 - t) ^ 2 / ((1 - t ^ (n + 1)) * (1 - t ^ (n + 3))) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  have d1 := (pos_one_sub_pow ht (n := n + 1) (by omega)).ne'
  have d2 := (pos_one_sub_pow ht (n := n + 3) (by omega)).ne'
  have d3 := (pos_one_sub_pow ht (n := 1 + (n + 1) + 1) (by omega)).ne'
  unfold K
  field_simp
  ring

/-- K − 1 az (n+2, n+2, n+2) hármasra, v = t^(n+1) jelöléssel: v·t/(1 + v·t + (v·t)²). -/
lemma KB_sub {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (n : ℕ) :
    K t (n + 2) (n + 2) (n + 2) - 1 =
      t ^ (n + 1) * t / (1 + t ^ (n + 1) * t + (t ^ (n + 1) * t) ^ 2) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  have d1 := (pos_one_sub_pow ht (n := n + 2) (by omega)).ne'
  have d3 := (pos_one_sub_pow ht (n := n + 2 + (n + 2) + (n + 2)) (by omega)).ne'
  have d4 : 1 + t ^ (n + 1) * t + (t ^ (n + 1) * t) ^ 2 ≠ 0 := by positivity
  unfold K
  field_simp
  ring

/-- K folytonos minden olyan halmazon, ahol |t| < 1. -/
lemma K_contOn {S : Set ℝ} (hS : ∀ t ∈ S, |t| < 1) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ContinuousOn (fun t => K t x y z) S := by
  have e : (fun t => K t x y z) = fun t : ℝ =>
      (1 - t ^ (x + y)) * (1 - t ^ (y + z)) / ((1 - t ^ (x + y + z)) * (1 - t ^ y)) := by
    funext t; rfl
  rw [e]
  apply ContinuousOn.div
  · exact Continuous.continuousOn
      ((continuous_const.sub (continuous_pow _)).mul (continuous_const.sub (continuous_pow _)))
  · exact Continuous.continuousOn
      ((continuous_const.sub (continuous_pow _)).mul (continuous_const.sub (continuous_pow _)))
  · intro t ht
    exact mul_ne_zero (pos_one_sub_pow (hS t ht) (by omega)).ne' (pos_one_sub_pow (hS t ht) hy).ne'

/-- ρ-nál ((1 − ρ)² = ρ) a különbség pozitív. -/
lemma F_rho_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (heq : (1 - ρ) ^ 2 = ρ) (n : ℕ) :
    K ρ (n + 2) (n + 2) (n + 2) < K ρ 1 (n + 1) 1 := by
  have a := KA_sub h0 h1 n
  have b := KB_sub h0 h1 n
  rw [heq] at a
  have hρ' : |ρ| < 1 := by rw [abs_of_pos h0]; exact h1
  have p1 := pos_one_sub_pow hρ' (n := n + 1) (by omega)
  have p3 := pos_one_sub_pow hρ' (n := n + 3) (by omega)
  have q : 0 < ρ ^ (n + 1) * ρ := mul_pos (pow_pos h0 _) h0
  have q1 : 0 < ρ ^ (n + 1) := pow_pos h0 _
  have q3 : 0 < ρ ^ (n + 3) := pow_pos h0 _
  have hd0 : 0 < (1 - ρ ^ (n + 1)) * (1 - ρ ^ (n + 3)) := mul_pos p1 p3
  have hd : (1 - ρ ^ (n + 1)) * (1 - ρ ^ (n + 3)) < 1 :=
    calc (1 - ρ ^ (n + 1)) * (1 - ρ ^ (n + 3)) ≤ (1 - ρ ^ (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) p1.le
      _ < 1 := by linarith
  have i1 : ρ ^ (n + 1) * ρ < K ρ 1 (n + 1) 1 - 1 := by
    rw [a, lt_div_iff₀ hd0]
    exact mul_lt_of_lt_one_right q hd
  have hE : 0 < 1 + ρ ^ (n + 1) * ρ + (ρ ^ (n + 1) * ρ) ^ 2 := by positivity
  have i2 : K ρ (n + 2) (n + 2) (n + 2) - 1 < ρ ^ (n + 1) * ρ := by
    rw [b, div_lt_iff₀ hE]
    apply lt_mul_of_one_lt_right q
    have : 0 < (ρ ^ (n + 1) * ρ) ^ 2 := by positivity
    linarith
  linarith

/-- A τ-nál használt valós egyenlőtlenség (absztrakt alak). -/
lemma key_ineq {τ s v w : ℝ} (h0 : 0 < τ) (hτ1 : τ < 1) (hv0 : 0 < v) (hvs : v ≤ s)
    (hw0 : 0 ≤ w) (hws : w ≤ s) (hu : v * τ ≤ s) (hu1 : v * τ ≤ 1) (hv1 : v < 1) (hw1 : w < 1)
    (hd : 2 * s < τ - (1 - τ) ^ 2) :
    v * (1 - τ) ^ 2 / ((1 - v) * (1 - w)) < v * τ / (1 + v * τ + (v * τ) ^ 2) := by
  have hD : 0 < (1 - v) * (1 - w) := mul_pos (by linarith) (by linarith)
  have hu0 : 0 ≤ v * τ := (mul_pos hv0 h0).le
  have hE : 0 < 1 + v * τ + (v * τ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hD hE]
  have h1 : (v * τ) ^ 2 ≤ v * τ := by rw [sq]; exact mul_le_of_le_one_right hu0 hu1
  have h2 : 1 + v * τ + (v * τ) ^ 2 ≤ 1 + 2 * s := by linarith
  have e3 : (1 - v) * (1 - w) = 1 - v - w + v * w := by ring
  have h3 : 1 - 2 * s ≤ (1 - v) * (1 - w) := by rw [e3]; linarith [mul_nonneg hv0.le hw0]
  have h4 : (1 - τ) ^ 2 * (1 + v * τ + (v * τ) ^ 2) ≤ (1 - τ) ^ 2 * (1 + 2 * s) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h5 : τ * (1 - 2 * s) ≤ τ * ((1 - v) * (1 - w)) := mul_le_mul_of_nonneg_left h3 h0.le
  have hτ2 : τ ^ 2 ≤ τ := by rw [sq]; exact mul_le_of_le_one_right h0.le hτ1.le
  have e6 : (1 - τ) ^ 2 = 1 - 2 * τ + τ ^ 2 := by ring
  have h6 : (1 - τ) ^ 2 + τ ≤ 1 := by rw [e6]; linarith
  have hs0 : 0 ≤ s := le_trans hv0.le hvs
  have h7 : 2 * s * ((1 - τ) ^ 2 + τ) ≤ 2 * s := mul_le_of_le_one_right (by linarith) h6
  have e8 : (1 - τ) ^ 2 * (1 + 2 * s) = (1 - τ) ^ 2 + 2 * s * ((1 - τ) ^ 2 + τ) - 2 * s * τ := by
    ring
  have e9 : τ * (1 - 2 * s) = τ - 2 * s * τ := by ring
  have key : (1 - τ) ^ 2 * (1 + v * τ + (v * τ) ^ 2) < τ * ((1 - v) * (1 - w)) := by
    linarith
  have := mul_lt_mul_of_pos_left key hv0
  calc v * (1 - τ) ^ 2 * (1 + v * τ + (v * τ) ^ 2)
      = v * ((1 - τ) ^ 2 * (1 + v * τ + (v * τ) ^ 2)) := by ring
    _ < v * (τ * ((1 - v) * (1 - w))) := this
    _ = v * τ * ((1 - v) * (1 - w)) := by ring

/-- τ-nál, ha τ^n < (τ − (1 − τ)²)/2, a különbség negatív. -/
lemma F_tau_neg {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {n : ℕ}
    (hn : τ ^ n < (τ - (1 - τ) ^ 2) / 2) :
    K τ 1 (n + 1) 1 < K τ (n + 2) (n + 2) (n + 2) := by
  have a := KA_sub h0 h1 n
  have b := KB_sub h0 h1 n
  have hv0 : 0 < τ ^ (n + 1) := pow_pos h0 _
  have hw0 : 0 < τ ^ (n + 3) := pow_pos h0 _
  have hvs : τ ^ (n + 1) ≤ τ ^ n := pow_le_pow_of_le_one h0.le h1.le (by omega)
  have hws : τ ^ (n + 3) ≤ τ ^ n := pow_le_pow_of_le_one h0.le h1.le (by omega)
  have hv1 : τ ^ (n + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
  have hw1 : τ ^ (n + 3) < 1 := pow_lt_one₀ h0.le h1 (by omega)
  have hu1 : τ ^ (n + 1) * τ ≤ 1 := by
    have := mul_le_mul hv1.le h1.le h0.le zero_le_one
    linarith
  have hu : τ ^ (n + 1) * τ ≤ τ ^ n := by
    have := mul_le_of_le_one_right hv0.le h1.le
    linarith
  have k := key_ineq h0 h1 hv0 hvs hw0.le hws hu hu1 hv1 hw1 (by linarith)
  linarith [a, b, k]

/-- **A pozitív határ éles.** Minden τ ∈ (ρ, 1)-hez (ρ = (3 − √5)/2 = 1/φ²) van t ∈ (ρ, τ) és n,
amelyre K(t; 1, n+1, 1) = K(t; n+2, n+2, n+2). -/
theorem pos_sharp {τ : ℝ} (hτ : (3 - Real.sqrt 5) / 2 < τ) (hτ1 : τ < 1) :
    ∃ t : ℝ, (3 - Real.sqrt 5) / 2 < t ∧ t < τ ∧
      ∃ n : ℕ, K t 1 (n + 1) 1 = K t (n + 2) (n + 2) (n + 2) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5a : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have s5b : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (3 - Real.sqrt 5) / 2 := ⟨_, rfl⟩
  rw [← hρ] at hτ ⊢
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρeq : (1 - ρ) ^ 2 = ρ := by rw [hρ]; nlinarith
  have hτ0 : 0 < τ := by linarith
  -- τ − (1 − τ)² = (τ − ρ)(ρ' − τ) > 0, ρ' = (3 + √5)/2
  have hδ : 0 < τ - (1 - τ) ^ 2 := by
    have m := mul_pos (sub_pos.mpr hτ) (by linarith : (0 : ℝ) < (3 + Real.sqrt 5) / 2 - τ)
    have e : (τ - ρ) * ((3 + Real.sqrt 5) / 2 - τ) = τ - (1 - τ) ^ 2 := by rw [hρ]; nlinarith
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < (τ - (1 - τ) ^ 2) / 2) hτ1
  have hFρ := F_rho_pos hρ0 hρ1 hρeq n
  have hFτ := F_tau_neg hτ0 hτ1 hn
  have hS : ∀ t ∈ Set.Icc ρ τ, |t| < 1 := by
    intro t ht
    rw [abs_of_pos (lt_of_lt_of_le hρ0 ht.1)]
    exact lt_of_le_of_lt ht.2 hτ1
  have hcont : ContinuousOn (fun t => K t 1 (n + 1) 1 - K t (n + 2) (n + 2) (n + 2))
      (Set.Icc ρ τ) :=
    (K_contOn hS le_rfl (by omega)).sub (K_contOn hS (by omega) (by omega))
  obtain ⟨t, ⟨ha, hb⟩, ht0⟩ := intermediate_value_Icc' hτ.le hcont
    (⟨by linarith, by linarith⟩ :
      (0 : ℝ) ∈ Set.Icc (K τ 1 (n + 1) 1 - K τ (n + 2) (n + 2) (n + 2))
        (K ρ 1 (n + 1) 1 - K ρ (n + 2) (n + 2) (n + 2)))
  have ht0 : K t 1 (n + 1) 1 - K t (n + 2) (n + 2) (n + 2) = 0 := ht0
  have ha' : ρ < t := by
    rcases eq_or_lt_of_le ha with e | e
    · rw [← e] at ht0; linarith
    · exact e
  have hb' : t < τ := by
    rcases eq_or_lt_of_le hb with e | e
    · rw [e] at ht0; linarith
    · exact e
  exact ⟨t, ha', hb', n, by linarith⟩

/-- **A pozitív oldal éles határa, együtt.** (1) Ha 0 < t ≤ ρ, K injektív (az ablak-tétel);
(2) minden τ ∈ (ρ, 1)-hez van t ∈ (ρ, τ), ahol két különböző hármas (a középső közük más) ütközik. -/
theorem pos_sharp_full :
    (∀ t : ℝ, 0 < t → t ≤ (3 - Real.sqrt 5) / 2 → ∀ {x y z x' y' z' : ℕ}, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      1 ≤ x' → 1 ≤ y' → 1 ≤ z' → K t x y z = K t x' y' z' →
      y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x'))) ∧
    (∀ τ : ℝ, (3 - Real.sqrt 5) / 2 < τ → τ < 1 →
      ∃ t : ℝ, (3 - Real.sqrt 5) / 2 < t ∧ t < τ ∧ ∃ n : ℕ,
        K t 1 (n + 1) 1 = K t (n + 2) (n + 2) (n + 2) ∧ n + 1 ≠ n + 2) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5a : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have s5b : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  refine ⟨?_, ?_⟩
  · intro t h0 hρ x y z x' y' z' hx hy hz hx' hy' hz' h
    have h1 : t < 1 := by linarith
    refine pos_injective h0 h1 ?_ hx hy hz hx' hy' hz' h
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (3 - Real.sqrt 5) / 2 - t)
      (by linarith : (0 : ℝ) ≤ (3 + Real.sqrt 5) / 2 - t)
    nlinarith
  · intro τ hτ hτ1
    obtain ⟨t, h1, h2, n, hK⟩ := pos_sharp hτ hτ1
    exact ⟨t, h1, h2, n, hK, by omega⟩

end KettosviszonyAblak
