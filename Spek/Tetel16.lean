/-
  A 16. állítás (klasszikus): az inert prímek Fibonacci-rangjának paritása.
  „Egy különbség, egy nyitott szabály” (Molnár Gábor), 6.2 pont.

  Legyen p ≡ ±2 (mod 5) páratlan prím, z(p) a megjelenési rang (a legkisebb n > 0, amelyre p ∣ F(n)),
  k(p) = (p + 1)/z(p). Ekkor z(p) ∣ p + 1, 4 ∤ k(p), és
    • p ≡ 3 (mod 4) esetén z(p) páros és k(p) páratlan,
    • p ≡ 1 (mod 4) esetén z(p) páratlan és k(p) ≡ 2 (mod 4).

  A bizonyítás elemi (nem használ 𝔽(p²)-t):
    1. (5/p) = −1 a kvadratikus reciprocitásból (5 ≡ 1 mod 4);
    2. a Fibonacci-mátrixra 2M = 1 + S, S² = 5, és p-karakterisztikában (1 + S)^p = 1 + S^p = 1 − S,
       ebből F(p) ≡ −1 és F(p + 1) ≡ 0 (mod p);
    3. c = F(z + 1)-re F(n + z) ≡ c·F(n), a Cassini-azonosságból c² = (−1)^z, és c^k = −1.
  Készítette: Molnár Gábor és Opus (Claude Opus 5.5), Opus_R5, 2026-12-14.
  Lean 4.37.0-rc2 + Mathlib 52e777f.
-/
import Mathlib

open Nat

namespace Tetel16

/-! ## 1. Cassini-azonosság az egészeken -/

theorem cassini (n : ℕ) :
    (fib (n + 1) : ℤ) ^ 2 - (fib n : ℤ) * fib (n + 2) = (-1) ^ n := by
  induction n with
  | zero => simp [fib_add_two]
  | succ n ih =>
    have h1 : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
      rw [fib_add_two]; push_cast; ring
    have h2 : (fib (n + 3) : ℤ) = fib (n + 1) + fib (n + 2) := by
      rw [show n + 3 = (n + 1) + 2 by ring, fib_add_two]; push_cast; ring
    show (fib (n + 2) : ℤ) ^ 2 - (fib (n + 1) : ℤ) * fib (n + 3) = (-1) ^ (n + 1)
    rw [h2, pow_succ (-1 : ℤ) n, ← ih, h1]; ring

/-! ## 2. A Fibonacci-mátrix hatványai -/

/-- A Fibonacci-mátrix. -/
def M (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 0]

theorem M_pow (R : Type*) [CommRing R] (n : ℕ) :
    (M R) ^ (n + 1) = !![(fib (n + 2) : R), fib (n + 1); fib (n + 1), fib n] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, fib_add_two]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, fib_add_two] <;> push_cast <;> ring

/-! ## 3. (5/p) = −1, ha p ≡ ±2 (mod 5) -/

theorem nem_negyzet_2 : ¬ IsSquare (2 : ZMod 5) := by decide
theorem nem_negyzet_3 : ¬ IsSquare (3 : ZMod 5) := by decide

theorem five_not_square (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    ¬ IsSquare (5 : ZMod p) := by
  have h5p : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  -- key : IsSquare (p : ZMod 5) ↔ IsSquare ((5 : ℕ) : ZMod p)
  have hcast : ((5 : ℕ) : ZMod p) = (5 : ZMod p) := by norm_num
  rw [hcast] at key
  rw [← key, ← ZMod.natCast_mod p 5]
  rcases h5 with h | h <;> rw [h]
  · simpa using nem_negyzet_2
  · simpa using nem_negyzet_3

/-! ## 4. F(p) ≡ −1 és F(p + 1) ≡ 0 (mod p) -/

theorem fib_p_and_succ (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h5 : ¬ IsSquare (5 : ZMod p)) :
    (fib p : ZMod p) = -1 ∧ (fib (p + 1) : ZMod p) = 0 := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hodd : p % 2 = 1 := hp.out.mod_two_eq_one_iff_ne_two.mpr hp2
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h; exact h5 ⟨0, by simp [h]⟩
  -- 5^(p/2) = −1 (Euler-kritérium)
  have heuler : (5 : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p h5ne with h | h
    · exact absurd ((ZMod.euler_criterion p h5ne).mpr h) h5
    · exact h
  set S : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 2; 2, -1] with hS
  have hSS : S * S = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h2M : (2 : ZMod p) • M (ZMod p) = 1 + S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hS, M] <;> norm_num
  -- S^p = −S
  have hSp : S ^ p = -S := by
    have hpe : S ^ p = S ^ (2 * (p / 2) + 1) := congrArg (S ^ ·) (by omega)
    rw [hpe, pow_succ, pow_mul, sq, hSS, smul_pow, one_pow, heuler]
    simp
  -- (1 + S)^p = 1 + S^p
  have hfrob : (1 + S) ^ p = 1 + S ^ p :=
    by rw [add_pow_char_of_commute p (Commute.one_left S), one_pow]
  have h2p : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
  have hMp : (2 : ZMod p) • (M (ZMod p)) ^ p = 1 - S := by
    have := congrArg (· ^ p) h2M
    simp only [smul_pow, h2p] at this
    rw [this, hfrob, hSp]; abel
  have hpp : (M (ZMod p)) ^ p = (M (ZMod p)) ^ ((p - 1) + 1) := congrArg (M (ZMod p) ^ ·) (by omega)
  rw [hpp, M_pow, show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at hMp
  have e01 := congrFun (congrFun hMp 0) 1
  have e00 := congrFun (congrFun hMp 0) 0
  simp [hS] at e01 e00
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
    exact hp2 this
  constructor
  · have : (2 : ZMod p) * (fib p : ZMod p) = 2 * (-1) := by rw [e01]; ring
    exact mul_left_cancel₀ h2ne this
  · exact e00.resolve_left h2ne

/-! ## 5. A megjelenési rang -/

/-- `z` a `p` prím megjelenési rangja: a legkisebb pozitív index, amelyre `p ∣ F(z)`. -/
def IsRank (p z : ℕ) : Prop := 0 < z ∧ p ∣ fib z ∧ ∀ n, 0 < n → n < z → ¬ p ∣ fib n

/-- Ha `p ∣ F(n)` és `n > 0`, akkor a rang osztja `n`-t (a `fib_gcd` azonosságból). -/
theorem rank_dvd {p z n : ℕ} (hz : IsRank p z) (hn : 0 < n) (hpn : p ∣ fib n) : z ∣ n := by
  obtain ⟨hz0, hpz, hmin⟩ := hz
  have hg : p ∣ fib (Nat.gcd z n) := by rw [fib_gcd]; exact Nat.dvd_gcd hpz hpn
  have hgpos : 0 < Nat.gcd z n := Nat.gcd_pos_of_pos_left n hz0
  have hgle : Nat.gcd z n ≤ z := Nat.gcd_le_left n hz0
  have hgeq : Nat.gcd z n = z := by
    by_contra hne
    exact hmin _ hgpos (lt_of_le_of_ne hgle hne) hg
  rw [← hgeq]; exact Nat.gcd_dvd_right z n

/-- A rang létezik, ha `p` oszt egy pozitív indexű Fibonacci-számot. -/
theorem rank_exists {p m : ℕ} (hm : 0 < m) (hpm : p ∣ fib m) : ∃ z, IsRank p z := by
  classical
  have h : ∃ n, 0 < n ∧ p ∣ fib n := ⟨m, hm, hpm⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro n hn hlt hdvd
  exact Nat.find_min h hlt ⟨hn, hdvd⟩

/-! ## 6. A rang után: F(n + z) ≡ c·F(n), c² = (−1)^z -/

section Rang
variable {p : ℕ} [hp : Fact p.Prime] {z : ℕ}

theorem fib_add_rank (hz : IsRank p z) (n : ℕ) :
    (fib (n + z) : ZMod p) = (fib (z + 1) : ZMod p) * fib n := by
  have hz0 : (fib z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz.2.1
  rcases n with _ | n
  · simp [hz0]
  · have := fib_add z n
    rw [show n + 1 + z = z + n + 1 by ring, this]
    push_cast; rw [hz0]; ring

theorem fib_add_mul_rank (hz : IsRank p z) (n j : ℕ) :
    (fib (n + j * z) : ZMod p) = (fib (z + 1) : ZMod p) ^ j * fib n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) * z = (n + j * z) + z by ring, fib_add_rank hz, ih]; ring

theorem c_sq (hz : IsRank p z) :
    (fib (z + 1) : ZMod p) ^ 2 = (-1) ^ z := by
  obtain ⟨hz0, hpz, -⟩ := hz
  have hz0' : (fib z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpz
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have hc := congrArg (Int.cast : ℤ → ZMod p) (cassini w)
  push_cast at hc
  rw [show w + 2 = w + 1 + 1 by ring, hz0'] at hc
  have hfw : (fib w : ZMod p) = fib (w + 1 + 1) := by
    rw [show w + 1 + 1 = w + 2 by ring, fib_add_two]; push_cast; rw [hz0']; ring
  rw [hfw] at hc
  rw [pow_succ]
  linear_combination -hc

end Rang

/-! ## 7. A 16. állítás -/

theorem tetel16 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (h5 : p % 5 = 2 ∨ p % 5 = 3)
    (z : ℕ) (hz : IsRank p z) :
    z ∣ p + 1 ∧ ¬ 4 ∣ (p + 1) / z ∧
    (p % 4 = 3 → Even z ∧ Odd ((p + 1) / z)) ∧
    (p % 4 = 1 → Odd z ∧ (p + 1) / z % 4 = 2) := by
  have hns := five_not_square p hp2 h5
  obtain ⟨hFp, hFp1⟩ := fib_p_and_succ p hp2 hns
  have hdvd : z ∣ p + 1 :=
    rank_dvd hz (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hFp1)
  obtain ⟨k, hk⟩ := hdvd
  have hz0 := hz.1
  have hkdef : (p + 1) / z = k := by rw [hk]; exact Nat.mul_div_cancel_left k hz0
  rw [hkdef]
  set c : ZMod p := ((fib (z + 1) : ℕ) : ZMod p) with hc
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h; apply h2ne; linear_combination -h
  -- c^k = −1
  have hck : c ^ k = -1 := by
    have h1 := fib_add_mul_rank hz 1 k
    rw [show 1 + k * z = p + 2 by rw [mul_comm, ← hk]; ring] at h1
    have h2 : (fib (p + 2) : ZMod p) = fib p + fib (p + 1) := by rw [fib_add_two]; push_cast; ring
    rw [h2, hFp, hFp1] at h1
    simpa using h1.symm
  have hc2 : c ^ 2 = (-1) ^ z := c_sq hz
  -- páros rang ⇒ k páratlan
  have even_case : Even z → Odd k := by
    intro he
    rw [he.neg_one_pow] at hc2
    have : c = 1 ∨ c = -1 := by
      have hcc : c * c = 1 := by rw [← sq]; exact hc2
      exact mul_self_eq_one_iff.mp hcc
    rcases this with h | h
    · rw [h, one_pow] at hck; exact absurd hck.symm hneg
    · rw [h] at hck; exact (neg_one_pow_eq_neg_one_iff_odd hneg).mp hck
  -- páratlan rang ⇒ k ≡ 2 (mod 4) és −1 négyzet
  have odd_case : Odd z → k % 4 = 2 := by
    intro ho
    rw [ho.neg_one_pow] at hc2
    have hc4 : c ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, hc2]; norm_num
    have hkr : c ^ k = c ^ (k % 4) := by
      conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hc4, one_pow, one_mul]
    rw [hkr] at hck
    have hlt : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases h : k % 4
    · simp at hck; exact absurd hck.symm hneg
    · simp at hck
      rw [hck] at hc2; norm_num at hc2; exact absurd hc2.symm hneg
    · rfl
    · have : c = 1 := by
        have h3 : c ^ 3 = c ^ 2 * c := by ring
        rw [h3, hc2] at hck
        linear_combination -hck
      rw [this] at hc2; norm_num at hc2; exact absurd hc2.symm hneg
  have odd_sq : Odd z → p % 4 ≠ 3 := by
    intro ho
    rw [ho.neg_one_pow] at hc2
    exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨c, by rw [← hc2, sq]⟩
  -- p ≡ 1 (mod 4) ⇒ páratlan rang
  have one_odd : p % 4 = 1 → Odd z := by
    intro h4
    by_contra hnodd
    have he : Even z := Nat.not_odd_iff_even.mp hnodd
    have hko : Odd k := even_case he
    obtain ⟨w, hw⟩ := he
    -- w páratlan, mert z·k = p + 1 ≡ 2 (mod 4)
    have hwodd : Odd w := by
      obtain ⟨t, ht⟩ := hko
      rcases Nat.even_or_odd w with ⟨s, hs⟩ | hwo
      · exfalso
        have : p + 1 = 4 * (s * (2 * t + 1)) := by rw [hk, hw, hs, ht]; ring
        omega
      · exact hwo
    obtain ⟨u, hu⟩ := hwodd
    -- F(2w) = F(w)·(F(w−1) + F(w+1)), és F(w) ≢ 0
    have hwpos : 0 < w := by omega
    have hwlt : w < z := by omega
    have hFw : (fib w : ZMod p) ≠ 0 := by
      intro h
      exact hz.2.2 w hwpos hwlt ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hFz : (fib z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz.2.1
    -- w = 2u + 1, u' = 2u: F(w) = F(u'+1), F(u'), F(u'+2)
    have hdbl := fib_add (2 * u + 1) (2 * u)
    rw [show 2 * u + 1 + 2 * u + 1 = z by omega] at hdbl
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hdbl
    push_cast at hcast
    rw [hFz, show 2 * u + 1 + 1 = 2 * u + 2 by ring] at hcast
    have hw' : w = 2 * u + 1 := hu
    rw [hw'] at hFw
    -- 0 = F(w)·F(2u) + F(2u+2)·F(w), tehát F(2u) + F(2u+2) = 0
    have hL : (fib (2 * u) : ZMod p) + fib (2 * u + 2) = 0 := by
      have : (fib (2 * u + 1) : ZMod p) * (fib (2 * u) + fib (2 * u + 2)) = 0 := by
        linear_combination -hcast
      exact (mul_eq_zero.mp this).resolve_left hFw
    have h22 : (fib (2 * u + 2) : ZMod p) = fib (2 * u) + fib (2 * u + 1) := by
      rw [fib_add_two]; push_cast; ring
    -- Cassini 2u-ra: F(2u+1)² − F(2u)·F(2u+2) = 1
    have hcas := congrArg (Int.cast : ℤ → ZMod p) (cassini (2 * u))
    push_cast at hcas
    rw [pow_mul] at hcas; norm_num at hcas
    -- b = F(2u): F(2u+1) = −2b, és 5b² = 1
    set b : ZMod p := ((fib (2 * u) : ℕ) : ZMod p)
    set a : ZMod p := ((fib (2 * u + 1) : ℕ) : ZMod p)
    have ha : a = -2 * b := by rw [h22] at hL; linear_combination hL
    have h5b : (5 : ZMod p) * b ^ 2 = 1 := by
      rw [h22, ha] at hcas; linear_combination hcas
    apply hns
    have hb : b ≠ 0 := by intro hb0; rw [hb0] at h5b; simp at h5b
    refine ⟨b⁻¹, ?_⟩
    field_simp
    linear_combination h5b
  refine ⟨⟨k, hk⟩, ?_, ?_, ?_⟩
  · intro h4
    rcases Nat.even_or_odd z with he | ho
    · obtain ⟨t, ht⟩ := even_case he
      omega
    · have := odd_case ho; omega
  · intro h3
    rcases Nat.even_or_odd z with he | ho
    · exact ⟨he, even_case he⟩
    · exact absurd h3 (odd_sq ho)
  · intro h1
    have ho := one_odd h1
    exact ⟨ho, odd_case ho⟩

/-- Összefoglaló alak: minden p ≡ ±2 (mod 5) páratlan prímre a rang létezik, osztja p + 1-et,
és k = (p + 1)/z nem osztható 4-gyel. -/
theorem tetel16_letezes (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ z, IsRank p z ∧ z ∣ p + 1 ∧ ¬ 4 ∣ (p + 1) / z := by
  have hns := five_not_square p hp2 h5
  have hFp1 := (fib_p_and_succ p hp2 hns).2
  obtain ⟨z, hz⟩ := rank_exists (p := p) (m := p + 1) (by omega)
    ((ZMod.natCast_eq_zero_iff _ _).mp hFp1)
  obtain ⟨h1, h2, -, -⟩ := tetel16 p hp2 h5 z hz
  exact ⟨z, hz, h1, h2⟩

end Tetel16

#print axioms Tetel16.tetel16
#print axioms Tetel16.tetel16_letezes
