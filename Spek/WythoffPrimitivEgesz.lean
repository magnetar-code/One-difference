/-
  Wythoff-tömb primitív sorai (OEIS A332938; Clark Kimberling, 2020. márc. 3., két sejtés).
  1. sejtés: legfeljebb öt egymást követő sor primitív, és öt el is érhető (36–40). Itt gépi bizonyítás.
  Kézi bizonyítás: Dotti (ChatGPT), 2026-12-30. Gépi bizonyítás: Opus, 2026-12-30.

  Az r-edik sor: W(r,k) = F(k+1)·⌊rφ⌋ + (r−1)·F(k). Első két tag a = t+r−1, b = 2t+r−1, t = ⌊rφ⌋,
  ezért gcd(a,b) = gcd(t, r−1) (els_ket_tag), és a rekurzió ezt a gcd-t végig megőrzi.

  Valós számok nélkül: ⌊rφ⌋ = ⌊(r + √(5r²))/2⌋ = (r + ⌊√(5r²)⌋) / 2 (egész osztás),
  hiszen r egész. Ezért t-t itt az egész négyzetgyökkel adjuk meg; ez pontosan ⌊rφ⌋.
-/
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-- q n = ⌊√(5n²)⌋ = ⌊n√5⌋ -/
def q (n : ℕ) : ℕ := Nat.sqrt (5 * n ^ 2)
/-- t n = ⌊nφ⌋ -/
def t (n : ℕ) : ℕ := (n + q n) / 2

/-- az r-edik Wythoff-sor primitív: első két tagjának nincs közös osztója -/
def Primitiv (r : ℕ) : Prop := Nat.gcd (t r) (r - 1) = 1

lemma els_ket_tag (r : ℕ) :
    Nat.gcd (t r + (r - 1)) (2 * t r + (r - 1)) = Nat.gcd (t r) (r - 1) := by
  have h1 : 2 * t r + (r - 1) = (t r + (r - 1)) + t r := by omega
  rw [h1, Nat.gcd_self_add_right, Nat.gcd_comm, Nat.gcd_self_add_right]

lemma q_also (n : ℕ) : q n ^ 2 ≤ 5 * n ^ 2 := Nat.sqrt_le' _
lemma q_felso (n : ℕ) : 5 * n ^ 2 < (q n + 1) ^ 2 := Nat.lt_succ_sqrt' _
lemma q_kicsi (n : ℕ) : 4 * q n ≤ 9 * n := by
  have := q_also n; nlinarith
lemma q_nagy (n : ℕ) : 20 * n < 9 * (q n + 1) := by
  have := q_felso n; nlinarith

lemma q_ketto (n : ℕ) : q n + 4 ≤ q (n+2) ∧ q (n+2) ≤ q n + 5 := by
  have a := q_also n; have b := q_felso n; have c := q_kicsi n; have d := q_nagy n
  have a2 := q_also (n+2); have b2 := q_felso (n+2)
  constructor
  · unfold q; rw [Nat.le_sqrt']; unfold q at a c; nlinarith
  · by_contra h; push Not at h
    have : (q n + 6) ^ 2 ≤ q (n+2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

lemma q_negy (n : ℕ) : q n + 8 ≤ q (n+4) ∧ q (n+4) ≤ q n + 9 := by
  have a := q_also n; have b := q_felso n; have c := q_kicsi n; have d := q_nagy n
  have a2 := q_also (n+4); have b2 := q_felso (n+4)
  constructor
  · unfold q; rw [Nat.le_sqrt']; unfold q at a c; nlinarith
  · by_contra h; push Not at h
    have : (q n + 10) ^ 2 ≤ q (n+4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

/-- 3 < 2φ < 4: két sorral odébb t 3-mal vagy 4-gyel nő -/
lemma ketto_lepes (n : ℕ) : t n + 3 ≤ t (n+2) ∧ t (n+2) ≤ t n + 4 := by
  have := q_ketto n; unfold t; omega
/-- 6 < 4φ < 7: négy sorral odébb t 6-tal vagy 7-tel nő -/
lemma negy_lepes (n : ℕ) : t n + 6 ≤ t (n+4) ∧ t (n+4) ≤ t n + 7 := by
  have := q_negy n; unfold t; omega

/-- páratlan sorszámú primitív sorban t páratlan -/
lemma paratlan (s : ℕ) (hs : s % 2 = 1) (h : Primitiv s) : t s % 2 = 1 := by
  by_contra hc
  have h2 : 2 ∣ Nat.gcd (t s) (s - 1) := Nat.dvd_gcd (by omega) (by omega)
  rw [h] at h2; norm_num at h2

/-- TÉTEL (Kimberling 1. sejtése): hat egymást követő Wythoff-sor nem lehet mind primitív. -/
theorem hat_nem_primitiv (r : ℕ) : ¬ ∀ i < 6, Primitiv (r + i) := by
  intro h
  obtain ⟨j, hj, hjs⟩ : ∃ j, j < 2 ∧ (r + j) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨0, by norm_num, by omega⟩
  have q0 := paratlan (r+j) hjs (h j (by omega))
  have q2 := paratlan (r+j+2) (by omega) (by
    have := h (j+2) (by omega); rwa [show r + (j+2) = r + j + 2 by omega] at this)
  have q4 := paratlan (r+j+4) (by omega) (by
    have := h (j+4) (by omega); rwa [show r + (j+4) = r + j + 4 by omega] at this)
  have d1 := ketto_lepes (r+j)
  have d2 := ketto_lepes (r+j+2)
  rw [show r + j + 2 + 2 = r + j + 4 by omega] at d2
  have d4 := negy_lepes (r+j)
  omega

lemma q_ert (n m : ℕ) (h1 : m ^ 2 ≤ 5 * n ^ 2) (h2 : 5 * n ^ 2 < (m + 1) ^ 2) : q n = m := by
  unfold q
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2)
  · exact Nat.le_sqrt'.mpr h1

/-- ellenőrző értékek: t = ⌊rφ⌋ a 35–41. sorra (56, 58, 59, 61, 63, 64, 66) -/
lemma t_ertekek : t 35 = 56 ∧ t 36 = 58 ∧ t 37 = 59 ∧ t 38 = 61 ∧ t 39 = 63 ∧ t 40 = 64 ∧ t 41 = 66 := by
  simp only [t, q_ert 35 78 (by norm_num) (by norm_num), q_ert 36 80 (by norm_num) (by norm_num),
    q_ert 37 82 (by norm_num) (by norm_num), q_ert 38 84 (by norm_num) (by norm_num),
    q_ert 39 87 (by norm_num) (by norm_num), q_ert 40 89 (by norm_num) (by norm_num),
    q_ert 41 91 (by norm_num) (by norm_num)]
  norm_num

/-- ÉLESSÉG: a 36–40. sorok mind primitívek, a 35. és a 41. nem. -/
theorem ot_eles : (∀ i < 5, Primitiv (36 + i)) ∧ ¬ Primitiv 35 ∧ ¬ Primitiv 41 := by
  obtain ⟨e35, e36, e37, e38, e39, e40, e41⟩ := t_ertekek
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp only [Primitiv, e36, e37, e38, e39, e40] <;> norm_num
  · simp only [Primitiv, e35]; norm_num
  · simp only [Primitiv, e41]; norm_num
