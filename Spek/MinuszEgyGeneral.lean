/-
  A −1 mint egyetlen generátor (Molnár Gábor kérdése; Opus, 2026-12-30).
  Egyetlen egész k-ból indulunk, és csak összeadhatjuk és szorozhatjuk azt, ami már megvan
  (kivonás nincs). TÉTEL: így pontosan akkor kapunk meg minden egész számot, ha k = −1.
  k ≥ 1: csak pozitív számok jönnek; k = 0: csak a 0; k ≤ −2: minden szám k többszöröse, az 1 sosem.
  k = −1: (−1)·(−1) = 1, 1 + (−1) = 0, és onnan összeadással mindkét irány.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-- a k-ból összeadással és szorzással elérhető egészek -/
inductive Gen (k : ℤ) : ℤ → Prop
  | alap : Gen k k
  | osszeg {x y : ℤ} : Gen k x → Gen k y → Gen k (x + y)
  | szorzat {x y : ℤ} : Gen k x → Gen k y → Gen k (x * y)

lemma gen_pozitiv {k : ℤ} (hk : 0 < k) : ∀ {x}, Gen k x → 0 < x
  | _, .alap => hk
  | _, .osszeg h1 h2 => add_pos (gen_pozitiv hk h1) (gen_pozitiv hk h2)
  | _, .szorzat h1 h2 => mul_pos (gen_pozitiv hk h1) (gen_pozitiv hk h2)

lemma gen_nulla : ∀ {x}, Gen 0 x → x = 0
  | _, .alap => rfl
  | _, .osszeg h1 h2 => by rw [gen_nulla h1, gen_nulla h2]; rfl
  | _, .szorzat h1 h2 => by rw [gen_nulla h1, gen_nulla h2]; rfl

lemma gen_tobbszoros {k : ℤ} : ∀ {x}, Gen k x → k ∣ x
  | _, .alap => dvd_refl k
  | _, .osszeg h1 h2 => Int.dvd_add (gen_tobbszoros h1) (gen_tobbszoros h2)
  | _, .szorzat h1 _ => dvd_mul_of_dvd_left (gen_tobbszoros h1) _

lemma gen_minusz_egy_termeszetes : ∀ n : ℕ, Gen (-1) (n : ℤ) ∧ Gen (-1) (-(n : ℤ))
  | 0 => by
    have h1 : Gen (-1) 1 := by simpa using (Gen.szorzat Gen.alap Gen.alap : Gen (-1) ((-1) * (-1)))
    have h0 : Gen (-1) 0 := by simpa using (Gen.osszeg h1 Gen.alap : Gen (-1) (1 + (-1)))
    exact ⟨by simpa using h0, by simpa using h0⟩
  | n + 1 => by
    obtain ⟨hp, hn⟩ := gen_minusz_egy_termeszetes n
    have h1 : Gen (-1) 1 := by simpa using (Gen.szorzat Gen.alap Gen.alap : Gen (-1) ((-1) * (-1)))
    refine ⟨?_, ?_⟩
    · have := Gen.osszeg hp h1; push_cast; exact this
    · have := Gen.osszeg hn (Gen.alap : Gen (-1) (-1)); push_cast
      rwa [show -((n : ℤ) + 1) = -(n : ℤ) + -1 by ring]

/-- TÉTEL: egyetlen kezdőszámból összeadással és szorzással pontosan akkor kapunk meg
    minden egész számot, ha a kezdőszám −1. -/
theorem csak_minusz_egy (k : ℤ) : (∀ x : ℤ, Gen k x) ↔ k = -1 := by
  constructor
  · intro h
    rcases lt_trichotomy k 0 with hk | hk | hk
    · -- k < 0: k | 1, tehát k = −1
      have hd := gen_tobbszoros (h 1)
      obtain ⟨c, hc⟩ := hd
      by_contra hne
      have hk2 : k ≤ -2 := by omega
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · nlinarith
      · subst hc0; simp at hc
      · nlinarith
    · subst hk; exact absurd (gen_nulla (h 1)) (by norm_num)
    · exact absurd (gen_pozitiv hk (h 0)) (lt_irrefl 0)
  · rintro rfl x
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg x
    · exact (gen_minusz_egy_termeszetes n).1
    · exact (gen_minusz_egy_termeszetes n).2
