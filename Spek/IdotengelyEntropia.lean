/-
  IdotengelyEntropia.lean
  A pillérek közti szakaszok növekedése, és a kettőzés visszafejtése a hetesből.

  1. Az [F(m), F(m+1)) fordulaton F(m−1) − 2 szám marad ki.
  2. Ha W a kimaradók száma egy fordulaton, ln W fordulatonként ln φ-hez tartó lépéssel nő.
     (A mintaterek ismert entrópiája: az egymás melletti 1-es nélküli kódoké éppen ln φ.)
  3. A lemaradás közben fordulatonként pontosan 2-vel nő.
  4. Az F(n) és a k·F(n) számok közül az első kimaradó pontosan akkor a 7, ha k = 2.

  Molnár Gábor: „Egy különbség, két irány, egy invariáns”. A szakaszok hossza és az entrópia
  gondolata Gáboré, a hetesből való visszafejtés kérdése Dottié (OpenAI). Formalizálás: Opus (Anthropic).
-/
import Spek.IdotengelyFeny

namespace IdoEntropia

open Real Filter Topology Idotengely

/-- A kimaradó számok száma az [F(t+4), F(t+5)) fordulaton. -/
noncomputable def W (t : ℕ) : ℕ := Kc (Nat.fib (t + 5)) - Kc (Nat.fib (t + 4))

theorem W_eq (t : ℕ) : W t + 2 = Nat.fib (t + 3) := by
  have h0 := Kc_fib t
  have h1 := Kc_fib (t + 1)
  have e : Nat.fib (t + 5) = Nat.fib (t + 3) + Nat.fib (t + 4) := Nat.fib_add_two
  have h1' : Kc (Nat.fib (t + 5)) + 2 * (t + 1) + 3 = Nat.fib (t + 5) := h1
  have p : 2 ≤ Nat.fib (t + 3) := by
    calc 2 = Nat.fib 3 := rfl
      _ ≤ Nat.fib (t + 3) := Nat.fib_mono (by omega)
  unfold W; omega

/-- A lemaradás minden fordulaton pontosan 2-vel nő. -/
theorem lag_step (t : ℕ) : D (Nat.fib (t + 5)) - D (Nat.fib (t + 4)) = 2 := by
  have h0 := IdoCsalad.lag_is_rapidity t
  have h1 := IdoCsalad.lag_is_rapidity (t + 1)
  have g := log_gold_pos.ne'
  rw [Real.log_pow, mul_div_assoc, div_self g, mul_one] at h0 h1
  have h1' : D (Nat.fib (t + 5)) = 2 * ((t + 1 + 4 : ℕ) : ℝ) - 5 := h1
  rw [h0, h1']; push_cast; ring

theorem W_ratio : Tendsto (fun t => (W (t + 1) : ℝ) / W t) atTop (𝓝 goldenRatio) := by
  have hf : Tendsto (fun n : ℕ => (Nat.fib (n + 1) : ℝ) / Nat.fib n) atTop (𝓝 goldenRatio) :=
    tendsto_fib_succ_div_fib_atTop
  have hf3 := hf.comp (tendsto_add_atTop_nat 3)
  have hi : Tendsto (fun t : ℕ => (Nat.fib (t + 3) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    have : t + 1 < Nat.fib (t + 1) + 2 + 1 := by
      have := Nat.le_fib_add_one (t + 1); omega
    have h2 : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
    have h3 : 1 ≤ Nat.fib (t + 2) := Nat.fib_pos.mpr (by omega)
    show t ≤ _
    omega
  have hz : Tendsto (fun t : ℕ => 2 / (Nat.fib (t + 3) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hi
  have key := (hf3.sub hz).div (hz.const_sub 1) (by norm_num)
  simp only [sub_zero, div_one] at key
  refine key.congr fun t => ?_
  have p : (0 : ℝ) < Nat.fib (t + 3) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have e0 : (W t : ℝ) = Nat.fib (t + 3) - 2 := by
    have := W_eq t; have : (W t : ℝ) + 2 = Nat.fib (t + 3) := by exact_mod_cast this
    linarith
  have e1 : (W (t + 1) : ℝ) = Nat.fib (t + 3 + 1) - 2 := by
    have := W_eq (t + 1)
    have : (W (t + 1) : ℝ) + 2 = Nat.fib (t + 1 + 3) := by exact_mod_cast this
    rw [show t + 3 + 1 = t + 1 + 3 by ring]; linarith
  simp only [Function.comp, Pi.div_apply]
  rw [e0, e1, div_sub_div_same, one_sub_div p.ne', div_div_div_cancel_right₀ p.ne']

/-- **ln W lépése fordulatonként ln φ-hez tart.** -/
theorem entropy_step :
    Tendsto (fun t => Real.log (W (t + 1)) - Real.log (W t)) atTop (𝓝 (Real.log goldenRatio)) := by
  refine (W_ratio.log goldenRatio_pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have pos : ∀ s, 1 ≤ s → (W s : ℝ) ≠ 0 := by
    intro s hs
    have h := W_eq s
    have : 3 ≤ Nat.fib (s + 3) := by
      calc 3 = Nat.fib 4 := rfl
        _ ≤ Nat.fib (s + 3) := Nat.fib_mono (by omega)
    have : W s ≠ 0 := by omega
    exact_mod_cast this
  exact Real.log_div (pos _ (by omega)) (pos _ ht)

/-- v pillér, ha a második család szorzója k. -/
def P (k v : ℕ) : Prop := (∃ n, 1 ≤ n ∧ Nat.fib n = v) ∨ (∃ n, 1 ≤ n ∧ k * Nat.fib n = v)

/-- 4 és 6 nem Fibonacci-szám, 7 sem. -/
lemma not_fib : ∀ n, Nat.fib n ≠ 4 ∧ Nat.fib n ≠ 6 ∧ Nat.fib n ≠ 7 := by
  intro n
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> decide
  · have : 8 ≤ Nat.fib n := by
      calc 8 = Nat.fib 6 := rfl
        _ ≤ Nat.fib n := Nat.fib_mono h
    omega

/-- **A hetes visszaadja a kettőzést:** 1–6 mind pillér és a 7 kimarad ⇔ k = 2. -/
theorem seven_iff_two (k : ℕ) : ((∀ v, 1 ≤ v → v ≤ 6 → P k v) ∧ ¬ P k 7) ↔ k = 2 := by
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨n, -, h4⟩ | ⟨n, hn, h4⟩ := h 4 (by norm_num) (by norm_num)
    · exact absurd h4 (not_fib n).1
    obtain ⟨m, -, h6⟩ | ⟨m, hm, h6⟩ := h 6 (by norm_num) (by norm_num)
    · exact absurd h6 (not_fib m).2.1
    have d4 : k ∣ 4 := ⟨_, h4.symm⟩
    have d6 : k ∣ 6 := ⟨_, h6.symm⟩
    have d2 : k ∣ 2 := by have := Nat.dvd_sub d6 d4; simpa using this
    have le := Nat.le_of_dvd two_pos d2
    interval_cases k
    · simp at h4
    · rw [one_mul] at h4; exact absurd h4 (not_fib n).1
    · rfl
  · rintro rfl
    constructor
    · intro v h1 h6
      interval_cases v
      · exact Or.inl ⟨1, by decide, by decide⟩
      · exact Or.inl ⟨3, by decide, by decide⟩
      · exact Or.inl ⟨4, by decide, by decide⟩
      · exact Or.inr ⟨3, by decide, by decide⟩
      · exact Or.inl ⟨5, by decide, by decide⟩
      · exact Or.inr ⟨4, by decide, by decide⟩
    · rintro (⟨n, -, h⟩ | ⟨n, -, h⟩)
      · exact (not_fib n).2.2 h
      · omega

end IdoEntropia

#print axioms IdoEntropia.W_eq
#print axioms IdoEntropia.lag_step
#print axioms IdoEntropia.entropy_step
#print axioms IdoEntropia.seven_iff_two
