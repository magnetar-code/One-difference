/-
  A4: a kimaradó számok és a Fibonacci-típusú sorok.
  Készítette: Molnár Gábor és Opus (Claude Opus 5.5), 2026-12-14.
  Lean 4.37.0-rc2 + Mathlib 52e777f.

  Fibonacci-típusú sor: G(n+2) = G(n+1) + G(n) (egész értékek, tetszőleges kezdőpár).
  Fő állítás: ha két ilyen sor két különböző helyen megegyezik, akkor attól a helytől
  kezdve mindenütt megegyeznek. Következmény: egy sor, amely nem az F (vagy a 2F)
  eltoltja, minden rögzített d eltolásra legfeljebb egyszer veszi fel az F(n+d)
  (illetve a 2F(n+d)) értéket.
-/
import Mathlib

namespace Metszet

open Nat (fib)

/-- Fibonacci-típusú egész sor. -/
def FibTipus (x : ℕ → ℤ) : Prop := ∀ n, x (n + 2) = x (n + 1) + x n

/-- Kifejtés: x(a + k + 1) = F(k+1)·x(a+1) + F(k)·x(a). -/
theorem kifejtes {x : ℕ → ℤ} (hx : FibTipus x) (a : ℕ) :
    ∀ k, x (a + k + 1) = (fib (k + 1) : ℤ) * x (a + 1) + (fib k : ℤ) * x a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ =>
      have := hx a
      simp [Nat.fib_two] at *
      rw [show a + 1 + 1 = a + 2 by ring, this]
    | (j + 2), ih =>
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      have e : x (a + (j + 2) + 1) = x (a + (j + 1) + 1) + x (a + j + 1) := by
        have := hx (a + j + 1)
        rw [show a + (j + 2) + 1 = a + j + 1 + 2 by ring,
          show a + (j + 1) + 1 = a + j + 1 + 1 by ring]
        exact this
      rw [e, h1, h0]
      have f1 : (fib (j + 2 + 1) : ℤ) = fib (j + 1 + 1) + fib (j + 1) := by
        rw [show j + 2 + 1 = (j + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring
      have f2 : (fib (j + 2) : ℤ) = fib (j + 1) + fib j := by
        rw [Nat.fib_add_two]; push_cast; ring
      rw [f1, f2]
      ring

/-- Két nulla után a sor attól kezdve azonosan nulla. -/
theorem ket_nulla {x : ℕ → ℤ} (hx : FibTipus x) {a b : ℕ} (hab : a < b)
    (ha : x a = 0) (hb : x b = 0) : ∀ n, a ≤ n → x n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  have e := kifejtes hx a k
  rw [hb, ha, mul_zero, add_zero] at e
  have hf : (fib (k + 1) : ℤ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have h1 : x (a + 1) = 0 := by
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h hf
    · exact h
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = a + j := ⟨n - a, by omega⟩
  rcases j with _ | j
  · simpa using ha
  · have := kifejtes hx a j
    rw [show a + (j + 1) = a + j + 1 by ring, this, h1, ha]
    ring

/-- **Két egyezés elég.** Ha két Fibonacci-típusú sor két különböző helyen
    megegyezik, attól a helytől kezdve mindenütt megegyeznek. -/
theorem ket_egyezes {x y : ℕ → ℤ} (hx : FibTipus x) (hy : FibTipus y) {a b : ℕ}
    (hab : a < b) (ha : x a = y a) (hb : x b = y b) : ∀ n, a ≤ n → x n = y n := by
  have hz : FibTipus (fun n => x n - y n) := by
    intro n; simp only; rw [hx n, hy n]; ring
  intro n hn
  have := ket_nulla hz hab (by simp [ha]) (by simp [hb]) n hn
  simpa [sub_eq_zero] using this

/-- Az eltolt Fibonacci-sor és kétszerese Fibonacci-típusú. -/
theorem fib_eltolt (d : ℕ) : FibTipus (fun n => (fib (n + d) : ℤ)) := by
  intro n; simp only
  rw [show n + 2 + d = (n + d) + 2 by ring, Nat.fib_add_two,
    show n + 1 + d = (n + d) + 1 by ring]; push_cast; ring

theorem ketF_eltolt (d : ℕ) : FibTipus (fun n => 2 * (fib (n + d) : ℤ)) := by
  intro n; simp only
  rw [show n + 2 + d = (n + d) + 2 by ring, Nat.fib_add_two,
    show n + 1 + d = (n + d) + 1 by ring]; push_cast; ring

/-- **Eltolásonként legfeljebb egy találat (F).** Ha G Fibonacci-típusú, és két különböző
    helyen G(n) = F(n + d), akkor G attól kezdve maga az eltolt Fibonacci-sor. -/
theorem egy_talalat_F {G : ℕ → ℤ} (hG : FibTipus G) (d : ℕ) {a b : ℕ} (hab : a < b)
    (ha : G a = fib (a + d)) (hb : G b = fib (b + d)) :
    ∀ n, a ≤ n → G n = fib (n + d) :=
  ket_egyezes hG (fib_eltolt d) hab ha hb

/-- **Eltolásonként legfeljebb egy találat (2F).** -/
theorem egy_talalat_2F {G : ℕ → ℤ} (hG : FibTipus G) (d : ℕ) {a b : ℕ} (hab : a < b)
    (ha : G a = 2 * fib (a + d)) (hb : G b = 2 * fib (b + d)) :
    ∀ n, a ≤ n → G n = 2 * fib (n + d) :=
  ket_egyezes hG (ketF_eltolt d) hab ha hb

/-- Példa: a Lucas-sor. Kezdőpár (2, 1); G(2) = 3 = F(4) és G(3) = 4 = 2F(3), de a sor
    nem eltolt F vagy 2F, tehát minden eltolásra legfeljebb egy találata van. -/
def Luc : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => Luc (n + 1) + Luc n

theorem luc_fibtipus : FibTipus Luc := fun _ => rfl

/-- A Lucas-sor nem eltolt Fibonacci-sor: L(0) = 2 = F(3), de L(1) = 1 ≠ F(4) = 3. -/
theorem luc_nem_eltolt : ¬ ∀ n, Luc n = fib (n + 3) := by
  intro h
  have := h 1
  simp [Luc] at this
  norm_num [Nat.fib_add_two] at this

end Metszet

#print axioms Metszet.ket_egyezes
#print axioms Metszet.egy_talalat_F
#print axioms Metszet.egy_talalat_2F
