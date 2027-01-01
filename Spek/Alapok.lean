import Mathlib
/-! „Egy különbség, két irány, egy invariáns: idő, fény és tér” – az 1–3. tétel pontosan abban az alakban, ahogy a cikkben áll.
A 3. tétel pontos feltétele (λ > 1, tartós növekedés): Dotti (OpenAI) javítása. Opus (Claude, Anthropic), 2026-12-27. -/
namespace Alapok
open Real

/-- 1. tétel: a szabály pontosan akkor olvasható visszafelé minden egész párról egészben, ha e = ±1. -/
theorem ket_irany (a e : ℤ) :
    (∀ y z : ℤ, ∃ x : ℤ, z = a * y + e * x) ↔ e = 1 ∨ e = -1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h 0 1
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one x (by linarith))
  · rintro (rfl | rfl) y z
    · exact ⟨z - a * y, by ring⟩
    · exact ⟨a * y - z, by ring⟩

/-- Egytagú szabály: két irányban csak állandó nagyságú sor; a kéttagú a legrövidebb, amely nőhet. -/
theorem egytagu (e : ℤ) (h : ∀ y : ℤ, ∃ x : ℤ, y = e * x) (x : ℤ) : |e * x| = |x| := by
  obtain ⟨x', hx⟩ := h 1
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one x' hx.symm) with rfl | rfl <;> simp

/-- 2. tétel. -/
theorem invarians (a e p q : ℤ) (he : e = 1 ∨ e = -1) :
    (a * p + e * q) ^ 2 - a * (a * p + e * q) * p - e * p ^ 2 = -e * (p ^ 2 - a * p * q - e * q ^ 2) := by
  rcases he with rfl | rfl <;> ring

/-- 3. tétel: ha az arány 1-nél nagyobb, akkor legalább φ, és pontosan φ csak a Fibonacci-szabálynál. -/
theorem legkisebb {a e : ℤ} (he : e = 1 ∨ e = -1) {l : ℝ} (hl : 1 < l) (h : l ^ 2 = a * l + e) :
    goldenRatio ≤ l ∧ (l = goldenRatio ↔ a = 1 ∧ e = 1) := by
  have g2 := goldenRatio_sq
  have g1 := one_lt_goldenRatio
  have key : ∀ {x : ℝ}, 1 < x → x + 1 ≤ x ^ 2 → goldenRatio ≤ x := by
    intro x hx hh; by_contra c; push_neg at c; nlinarith
  rcases he with rfl | rfl
  · push_cast at h
    have ha : 1 ≤ a := by
      by_contra c
      have : (a : ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
      nlinarith
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    refine ⟨key hl (by nlinarith), ?_, ?_⟩
    · intro e; subst e
      have : (a : ℝ) = 1 := by
        have : ((a : ℝ) - 1) * goldenRatio = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      exact ⟨by exact_mod_cast this, rfl⟩
    · rintro ⟨rfl, -⟩
      push_cast at h
      refine le_antisymm ?_ (key hl (by linarith))
      by_contra c; push_neg at c; nlinarith
  · push_cast at h
    have ha : 3 ≤ a := by
      by_contra c
      have : (a : ℝ) ≤ 2 := by exact_mod_cast (by omega : a ≤ 2)
      nlinarith [sq_nonneg (l - 1), mul_pos (sub_pos.2 hl) (sub_pos.2 hl)]
    have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
    have h3 : l + 1 < l ^ 2 := by nlinarith
    refine ⟨key hl h3.le, ?_, ?_⟩
    · intro e; subst e; linarith
    · rintro ⟨-, h⟩; norm_num at h

/-- Miért kell a λ > 1: az a = 2, e = −1 szabály 0, 1 kezdéssel nő (0, 1, 2, 3, …), de az aránya 1-hez tart. -/
theorem linearis_kivetel (n : ℕ) : ((n + 2 : ℤ)) = 2 * (n + 1) + (-1) * n := by ring

#print axioms ket_irany
#print axioms invarians
#print axioms legkisebb
end Alapok
