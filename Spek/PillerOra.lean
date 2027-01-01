/-
A pillér-órán mért tágulás soha nem lassul.
Kérdés: Molnár Gábor. Előzetes rögzítés: 2026-12-26_Lassulas_gyorsulas_elozetes_rogzites.md.
Formalizálás: Opus (Anthropic), 2026. december 26.
A pillérek 3-tól sorban: 3, 4, 5, 6, 8, 10, 13, 16, … = F(4), 2F(3), F(5), 2F(4), F(6), 2F(5), …
-/
import Mathlib

namespace PillerOra

/-- A pillérek 3-tól, növekvő sorban. -/
def p (j : ℕ) : ℕ := if j % 2 = 0 then Nat.fib (j / 2 + 4) else 2 * Nat.fib (j / 2 + 3)

lemma p_even (t : ℕ) : p (2 * t) = Nat.fib (t + 4) := by
  simp [p]

lemma p_odd (t : ℕ) : p (2 * t + 1) = 2 * Nat.fib (t + 3) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [p, h1, h2]

/-- A két lépés egy fordulaton: F(t+1), majd F(t+2). -/
theorem step_even (t : ℕ) : p (2 * t + 1) = p (2 * t) + Nat.fib (t + 1) := by
  rw [p_even, p_odd]
  have h1 := Nat.fib_add_two (n := t + 1)
  have h2 := Nat.fib_add_two (n := t + 2)
  norm_num [add_assoc] at h1 h2 ⊢
  omega

theorem step_odd (t : ℕ) : p (2 * t + 2) = p (2 * t + 1) + Nat.fib (t + 2) := by
  have h0 : 2 * t + 2 = 2 * (t + 1) := by ring
  rw [h0, p_even, p_odd]
  have h1 := Nat.fib_add_two (n := t + 1)
  have h2 := Nat.fib_add_two (n := t + 2)
  have h3 := Nat.fib_add_two (n := t + 3)
  norm_num [add_assoc, add_comm, add_left_comm] at h1 h2 h3 ⊢
  omega

/-- A sor szigorúan nő. -/
theorem p_lt (j : ℕ) : p j < p (j + 1) := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · rw [step_even]; have := Nat.fib_pos.2 (show 0 < t + 1 by omega); omega
  · rw [step_odd]; have := Nat.fib_pos.2 (show 0 < t + 2 by omega); omega

/-- Pontosan a pillérek (F(n) vagy 2F(n)) 3-tól: semmi nem marad ki, semmi nem kerül be. -/
theorem mem_iff (v : ℕ) (hv : 3 ≤ v) :
    (∃ j, p j = v) ↔ (∃ n, Nat.fib n = v) ∨ (∃ n, 2 * Nat.fib n = v) := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · exact Or.inl ⟨_, (p_even t).symm⟩
    · exact Or.inr ⟨_, (p_odd t).symm⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have hn : 4 ≤ n := by
        by_contra h
        have h' : n ≤ 3 := by omega
        interval_cases n <;> simp [Nat.fib] at hv
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ⟨2 * t, p_even t⟩
    · have hn : 3 ≤ n := by
        by_contra h
        have h' : n ≤ 2 := by omega
        interval_cases n <;> simp [Nat.fib] at hv
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ⟨2 * t + 1, p_odd t⟩

/-- **V1.** A pillér-órán a tágulás soha nem lassul: a második különbség nem negatív. -/
theorem never_slows (j : ℕ) : 2 * p (j + 1) ≤ p (j + 2) + p j := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have h1 := step_even t
    have h2 := step_odd t
    have h3 : Nat.fib (t + 1) ≤ Nat.fib (t + 2) := Nat.fib_mono (by omega)
    omega
  · have h1 := step_odd t
    have h2 := step_even (t + 1)
    have e1 : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
    rw [e1] at h2
    have h2' : p (2 * t + 1 + 2) = p (2 * t + 1 + 1) + Nat.fib (t + 2) := h2
    have h1' : p (2 * t + 1 + 1) = p (2 * t + 1) + Nat.fib (t + 2) := h1
    omega

/-- Az első pillérek (1, 2, 3, 4, 5, 6) egyenletesen, egyesével jönnek. -/
theorem start : p 0 = 3 ∧ p 1 = 4 ∧ p 2 = 5 ∧ p 3 = 6 ∧ p 4 = 8 := by decide

/-- **Az ok.** Az összeadási szabály bármely nem csökkenő, nem negatív kezdetnél
legfeljebb egyetlen lassuló lépést enged: a másodiktól kezdve soha nem lassul. -/
theorem rule_never_slows (R : ℕ → ℕ) (h : ∀ n, R (n + 2) = R (n + 1) + R n)
    (h0 : R 0 ≤ R 1) (n : ℕ) : 2 * R (n + 2) ≤ R (n + 3) + R (n + 1) := by
  have h1 := h (n + 1)
  have h2 := h n
  have h3 : R n ≤ R (n + 1) := by
    cases n with
    | zero => exact h0
    | succ k =>
      have h4 : R (k + 1 + 1) = R (k + 1) + R k := h k
      omega
  have h1' : R (n + 3) = R (n + 2) + R (n + 1) := h1
  omega

/-- **V3.** A kimaradó számok óráján a fordulat átlagos lépése F/(F−2): fordulatról fordulatra
kisebb, de mindig nagyobb 1-nél. Végig lassul, gyorsulásba nem fordul. -/
theorem missing_clock_slows {x y : ℝ} (hx : 2 < x) (hxy : x < y) :
    y / (y - 2) < x / (x - 2) ∧ 1 < y / (y - 2) := by
  have h1 : 0 < x - 2 := by linarith
  have h2 : 0 < y - 2 := by linarith
  constructor
  · rw [div_lt_div_iff₀ h2 h1]; nlinarith
  · rw [lt_div_iff₀ h2]; linarith

end PillerOra

#print axioms PillerOra.never_slows
#print axioms PillerOra.mem_iff
#print axioms PillerOra.p_lt
#print axioms PillerOra.rule_never_slows
#print axioms PillerOra.missing_clock_slows
