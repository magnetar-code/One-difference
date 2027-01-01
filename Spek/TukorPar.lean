/-
  A tükörpár csak m = 1-re (a matematikai cikk 20. és 21. tétele), A2 feladat.
  Készítette: Molnár Gábor és Opus (Claude Opus 5.5), 2026-12-14.
  Lean 4.37.0-rc2 + Mathlib 52e777f.

  Az m-edrendű sor: G(0) = 0, G(1) = 1, G(k+1) = m·G(k) + G(k−1), a társsora
  H(k) = G(k−1) + G(k+1). m = 1-re ez F és L, m = 2-re a Pell- és a Pell–Lucas-sor.
  Az m-edrendű diagramon a v szám a G(k) ≤ v < G(k+1) fordulaton áll.

  Indexelés: a cikk k ≥ 1 indexét itt k = n + 1 alakban írjuk, hogy ne kelljen
  természetes számokból kivonni. Így `H m n` a cikk H(n+1)-e, `R m n` a cikk R(n+1)-e.
-/
import Mathlib

namespace TukorPar

/-- Az m-edrendű sor: G(0) = 0, G(1) = 1, G(n+2) = m·G(n+1) + G(n). -/
def G (m : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => m * G m (n + 1) + G m n

@[simp] lemma G_zero (m : ℤ) : G m 0 = 0 := rfl
@[simp] lemma G_one (m : ℤ) : G m 1 = 1 := rfl
lemma G_succ_succ (m : ℤ) (n : ℕ) : G m (n + 2) = m * G m (n + 1) + G m n := rfl

/-- A társsor: `H m n = G(n) + G(n+2)`, vagyis a cikk H(n+1) = G(n) + G(n+2)-je. -/
def H (m : ℤ) (n : ℕ) : ℤ := G m n + G m (n + 2)

/-- A társsor tükörképe a saját fordulatán (a cikk R(n+1)-e):
    R = G(n+2) + G(n+3) − H, vagyis a fordulat két végpontjára tükrözött pont.
    Ha H a fordulaton θ szögben áll, R a 360° − θ szögben. -/
def R (m : ℤ) (n : ℕ) : ℤ := G m (n + 2) + G m (n + 3) - H m n

/-! ## 1. m = 1: a Fibonacci-sor -/

/-- m = 1-re G a Fibonacci-sor. -/
theorem G_one_eq_fib (n : ℕ) : G 1 n = (Nat.fib n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | (k + 2), ih =>
      rw [G_succ_succ, ih (k + 1) (by omega), ih k (by omega), Nat.fib_add_two]
      push_cast
      ring

/-! ## 2. A tükörkép zárt alakja -/

/-- **A tükörkép zárt alakja:** R(n+1) = (m² + 1)·G(n+1) + (m − 1)·G(n). -/
theorem R_eq (m : ℤ) (n : ℕ) :
    R m n = (m ^ 2 + 1) * G m (n + 1) + (m - 1) * G m n := by
  simp only [R, H]
  rw [show n + 3 = (n + 1) + 2 from rfl, G_succ_succ m (n + 1), G_succ_succ m n]
  ring

/-! ## 3. A 21. tétel: a tükörkapcsolat az m = 1 esetet jellemzi -/

/-- **21. tétel (a tükörpár csak m = 1-re).** A társsor tükörképe pontosan akkor
    állandószorosa a sornak (R(k) = c·G(k) minden k ≥ 1-re, c tetszőleges racionális),
    ha m = 1. A tétel minden egész m-re szól, nem csak m ≥ 1-re. -/
theorem tukor_csak_m1 (m : ℤ) :
    (∃ c : ℚ, ∀ n : ℕ, (R m n : ℚ) = c * (G m (n + 1) : ℚ)) ↔ m = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    have g2 : G m 2 = m := by
      show m * G m 1 + G m 0 = m
      simp
    have e0 : R m 0 = m ^ 2 + 1 := by
      rw [R_eq]
      show (m ^ 2 + 1) * G m 1 + (m - 1) * G m 0 = _
      simp
    have e1 : R m 1 = (m ^ 2 + 1) * m + (m - 1) := by
      rw [R_eq]
      show (m ^ 2 + 1) * G m 2 + (m - 1) * G m 1 = _
      rw [g2, G_one]
      ring
    have h0 : (R m 0 : ℚ) = c * (G m 1 : ℚ) := hc 0
    have h1 : (R m 1 : ℚ) = c * (G m 2 : ℚ) := hc 1
    rw [e0, G_one] at h0
    rw [e1, g2] at h1
    push_cast at h0 h1
    have hc' : c = (m : ℚ) ^ 2 + 1 := by linarith
    rw [hc'] at h1
    have hm : (m : ℚ) = 1 := by linarith
    exact_mod_cast hm
  · rintro rfl
    refine ⟨2, fun n => ?_⟩
    rw [R_eq]
    push_cast
    ring

/-- m = 1-re a tükörkép pontosan a kettőzés: R(n+1) = 2·F(n+1)
    (a cikk 13. tétele: L(n) tükörképe 2F(n)). -/
theorem tukor_m1_kettozes (n : ℕ) : R 1 n = 2 * (Nat.fib (n + 1) : ℤ) := by
  rw [R_eq, G_one_eq_fib]
  ring

/-! ## 4. A 20. tétel: a társsor fordulata, minden m ≥ 1-re -/

lemma G_nonneg {m : ℤ} (hm : 1 ≤ m) : ∀ n : ℕ, 0 ≤ G m n
  | 0 => le_refl _
  | 1 => zero_le_one
  | (n + 2) => by
      rw [G_succ_succ]
      nlinarith [G_nonneg hm (n + 1), G_nonneg hm n]

lemma G_pos {m : ℤ} (hm : 1 ≤ m) : ∀ n : ℕ, 1 ≤ n → 1 ≤ G m n
  | 0, h => absurd h (by norm_num)
  | 1, _ => le_refl _
  | (n + 2), _ => by
      rw [G_succ_succ]
      nlinarith [G_pos hm (n + 1) (by omega), G_nonneg hm n]

/-- n ≥ 1-re a sor szigorúan nő: G(n+1) < G(n+2). -/
lemma G_lt {m : ℤ} (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) : G m (n + 1) < G m (n + 2) := by
  rw [G_succ_succ]
  nlinarith [G_pos hm n hn, G_nonneg hm (n + 1)]

/-- **20. tétel (a társsor fordulata).** Minden m ≥ 1-re és a cikk szerinti k ≥ 3-ra
    (itt n = k − 1 ≥ 2) a H(k) társszám a [G(k+1), G(k+2)) fordulaton áll, szigorúan
    a két végpont között, pontosan G(k−1) eltolással. -/
theorem tars_fordulat {m : ℤ} (hm : 1 ≤ m) (n : ℕ) (hn : 2 ≤ n) :
    G m (n + 2) < H m n ∧ H m n < G m (n + 3) ∧ H m n - G m (n + 2) = G m n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · show G m (k + 3) < G m (k + 1) + G m (k + 3)
    linarith [G_pos hm (k + 1) (by omega)]
  · show G m (k + 1) + G m (k + 3) < G m (k + 4)
    have e : G m (k + 4) = m * G m (k + 3) + G m (k + 2) := G_succ_succ m (k + 2)
    have hlt : G m (k + 1) < G m (k + 2) := G_lt hm k hk
    have hnn : 0 ≤ G m (k + 3) := G_nonneg hm (k + 3)
    rw [e]
    nlinarith
  · show G m (k + 1) + G m (k + 3) - G m (k + 3) = G m (k + 1)
    ring

/-- A tükörkép is a fordulaton áll (ugyanazon a [G(k+1), G(k+2)) fordulaton,
    360° − θ(H) szögben): ez a definícióból és a 20. tételből következik. -/
theorem tukor_fordulat {m : ℤ} (hm : 1 ≤ m) (n : ℕ) (hn : 2 ≤ n) :
    G m (n + 2) < R m n ∧ R m n < G m (n + 3) := by
  obtain ⟨h1, h2, _⟩ := tars_fordulat hm n hn
  constructor <;> simp only [R] <;> linarith

end TukorPar

#print axioms TukorPar.tukor_csak_m1
#print axioms TukorPar.tars_fordulat
#print axioms TukorPar.tukor_fordulat
#print axioms TukorPar.tukor_m1_kettozes
