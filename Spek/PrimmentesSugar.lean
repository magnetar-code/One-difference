/-
  Prímmentes Wythoff-sorok: a Vsemirnov-lefedés öröklődése (algebrai mag).
  Opus, 2026-12-30. Kézi bizonyítás: Dotti; a lefedés: M. Vsemirnov, J. Integer Sequences 7 (2004), 04.3.7.

  TÉTEL (wythoff_primmentes): ha az r-edik Wythoff-sorra
      r ≡ 177296481303  és  ⌊rφ⌋ ≡ 1821895895860356719878686795  (mod M),
  ahol M = 2·3·5·7·11·17·19·23·31·41·47·61·107·181·541·1103·2521, és r > 2521,
  akkor a sor EGYETLEN tagja sem prím.
  ⌊rφ⌋-t valós számok nélkül adjuk meg: t r = (r + ⌊√(5r²)⌋) / 2 (ugyanaz, mint a
  WythoffPrimitivEgesz.lean-ben). A sor: W(r,0) = t+r−1, W(r,1) = 2t+r−1, W(r,k+2) = W(r,k)+W(r,k+1).
  Nem része: hogy végtelen sok ilyen r van, és hogy a primitívek aránya pozitív (analitikus rész).
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-- Fibonacci-típusú sor, lineáris (pár-) rekurzióval -/
def par (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | n + 1 => ((par a b n).2, (par a b n).1 + (par a b n).2)

def sor (a b n : ℕ) : ℕ := (par a b n).1

lemma sor_zero (a b : ℕ) : sor a b 0 = a := rfl
lemma sor_one (a b : ℕ) : sor a b 1 = b := rfl
lemma sor_add_two (a b n : ℕ) : sor a b (n + 2) = sor a b n + sor a b (n + 1) := rfl

/-- eltolási azonosság: u(n+m+1) = F(m)·u(n) + F(m+1)·u(n+1) -/
lemma sor_eltol (a b n : ℕ) : ∀ m, sor a b (n + (m + 1)) = Nat.fib m * sor a b n + Nat.fib (m + 1) * sor a b (n + 1)
  | 0 => by simp
  | 1 => by simp [sor_add_two, Nat.fib_two]
  | m + 2 => by
    have h1 := sor_eltol a b n m
    have h2 := sor_eltol a b n (m + 1)
    have f2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have f3 : Nat.fib (m + 2 + 1) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    rw [show n + (m + 2 + 1) = (n + (m + 1)) + 2 by omega, sor_add_two,
      show n + (m + 1) + 1 = n + (m + 1 + 1) by omega, h1, h2,
      show m + 1 + 1 = m + 2 from rfl, f3, f2]
    ring

/-- ha p | F(m), m ≥ 1, és p | u(r), akkor p | u(r + k·m) minden k-ra -/
lemma oszt_periodikus (a b p m r : ℕ) (hm : 1 ≤ m) (hF : p ∣ Nat.fib m) (hr : p ∣ sor a b r) :
    ∀ k, p ∣ sor a b (r + k * m)
  | 0 => by simpa using hr
  | k + 1 => by
    have ih := oszt_periodikus a b p m r hm hF hr k
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [show r + (k + 1) * (j + 1) = (r + k * (j + 1)) + (j + 1) by ring, sor_eltol]
    exact Nat.dvd_add (Dvd.dvd.mul_left ih _) (Dvd.dvd.mul_right hF _)

/-- a sor maradéka csak a kezdőtagok maradékától függ -/
lemma sor_modEq (q a b a' b' : ℕ) (ha : a ≡ a' [MOD q]) (hb : b ≡ b' [MOD q]) :
    ∀ n, sor a b n ≡ sor a' b' n [MOD q] ∧ sor a b (n + 1) ≡ sor a' b' (n + 1) [MOD q]
  | 0 => ⟨ha, hb⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sor_modEq q a b a' b' ha hb n
    exact ⟨h2, by rw [sor_add_two, sor_add_two]; exact Nat.ModEq.add h1 h2⟩

/-- Vsemirnov kezdőtagjai és a fedőmodulus -/
def va : ℕ := 106276436867
def vb : ℕ := 35256392432
def M : ℕ := 1821895895860356790898731230

/-- a 17 lefedő hármas (p, m, r): p | F(m), p | u(r), és u(n) osztható p-vel, ha n ≡ r (mod m) -/
def harmasok : List (ℕ × ℕ × ℕ) :=
  [(2,3,1), (3,4,3), (5,5,4), (7,8,5), (11,10,6), (17,9,2), (19,18,14), (23,24,17), (31,30,0),
   (41,20,18), (47,16,9), (61,15,12), (107,36,8), (181,90,80), (541,90,62), (1103,48,33), (2521,60,48)]

lemma harmasok_jo : ∀ h ∈ harmasok, h.1 ∣ M ∧ 1 ≤ h.2.1 ∧ h.2.2 < h.2.1 ∧ h.2.1 ∣ 720 ∧
    h.1 ∣ Nat.fib h.2.1 ∧ h.1 ∣ sor va vb h.2.2 ∧ 2 ≤ h.1 ∧ h.1 ≤ 2521 := by
  decide +kernel

/-- a lefedés: minden n-hez van hármas, amelynek osztályába esik -/
lemma lefedes : ∀ n < 720, ∃ h ∈ harmasok, n % h.2.1 = h.2.2 := by
  decide +kernel

/-- TÉTEL (Vsemirnov-lefedés öröklődése): ha a' ≡ va, b' ≡ vb (mod M), akkor a sor
    minden tagja osztható a 17 fedőprím valamelyikével. -/
theorem fedes_orokles (a' b' : ℕ) (ha : va ≡ a' [MOD M]) (hb : vb ≡ b' [MOD M]) (n : ℕ) :
    ∃ p, 2 ≤ p ∧ p ≤ 2521 ∧ p ∣ sor a' b' n := by
  obtain ⟨h, hh, hn⟩ := lefedes (n % 720) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hM, hm1, hrm, h720, hF, hr, hp2, hp⟩ := harmasok_jo h hh
  obtain ⟨p, m, r⟩ := h
  simp only at *
  refine ⟨p, hp2, hp, ?_⟩
  -- p | u'(r), mert u'(r) ≡ u(r) (mod p)
  have hpr : p ∣ sor a' b' r := by
    have := (sor_modEq p va vb a' b' (Nat.ModEq.of_dvd hM ha) (Nat.ModEq.of_dvd hM hb) r).1
    exact (Nat.ModEq.dvd_iff this (dvd_refl p)).mp hr
  have hnm : n % m = r := by
    rw [← hn, Nat.mod_mod_of_dvd n h720]
  have := oszt_periodikus a' b' p m r hm1 hF hpr (n / m)
  rwa [show r + n / m * m = n by rw [← hnm]; exact Nat.mod_add_div' n m] at this

lemma sor_also (a b : ℕ) : ∀ n, min a b ≤ sor a b n ∧ min a b ≤ sor a b (n + 1)
  | 0 => ⟨min_le_left _ _, min_le_right _ _⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sor_also a b n
    exact ⟨h2, by rw [sor_add_two]; omega⟩

/-- KÖVETKEZMÉNY: ha a kezdőtagok nagyobbak 2521-nél, a sorban nincs prím. -/
theorem primmentes (a' b' : ℕ) (ha : va ≡ a' [MOD M]) (hb : vb ≡ b' [MOD M])
    (ha2 : 2521 < a') (hb2 : 2521 < b') (n : ℕ) : ¬ (sor a' b' n).Prime := by
  intro hq
  obtain ⟨p, hp2, hp, hd⟩ := fedes_orokles a' b' ha hb n
  have hge := (sor_also a' b' n).1
  rcases (Nat.Prime.eq_one_or_self_of_dvd hq p hd) with h | h
  · omega
  · have : min a' b' ≤ 2521 := by omega
    omega

/-- ⌊rφ⌋, valós számok nélkül -/
def t (r : ℕ) : ℕ := (r + Nat.sqrt (5 * r ^ 2)) / 2

def r0 : ℕ := 177296481303
def t0 : ℕ := 1821895895860356719878686795

/-- TÉTEL: az r ≡ r0, ⌊rφ⌋ ≡ t0 (mod M) feltételű Wythoff-sorokban (r > 2521) nincs prím. -/
theorem wythoff_primmentes (r : ℕ) (hr : r ≡ r0 [MOD M]) (ht : t r ≡ t0 [MOD M]) (hr2 : 2521 < r)
    (k : ℕ) : ¬ (sor (t r + r - 1) (2 * t r + r - 1) k).Prime := by
  have htr : r ≤ t r := by
    unfold t
    have : 2 * r ≤ Nat.sqrt (5 * r ^ 2) := Nat.le_sqrt'.mpr (by nlinarith)
    omega
  apply primmentes _ _ _ _ (by omega) (by omega)
  · -- t + r − 1 ≡ t0 + r0 − 1 = M + va ≡ va
    have h1 : t r + r - 1 + 1 ≡ t0 + r0 [MOD M] := by
      rw [show t r + r - 1 + 1 = t r + r by omega]; exact Nat.ModEq.add ht hr
    have h2 : t0 + r0 = (va + 1) + M * 1 := by norm_num [t0, r0, va, M]
    rw [h2] at h1
    have h4 : (va + 1) + M * 1 ≡ va + 1 [MOD M] := by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
    have h3 := h1.trans h4
    exact (Nat.ModEq.add_right_cancel' 1 h3).symm
  · have h1 : 2 * t r + r - 1 + 1 ≡ 2 * t0 + r0 [MOD M] := by
      rw [show 2 * t r + r - 1 + 1 = 2 * t r + r by omega]; exact Nat.ModEq.add (Nat.ModEq.mul_left 2 ht) hr
    have h2 : 2 * t0 + r0 = (vb + 1) + M * 2 := by norm_num [t0, r0, vb, M]
    rw [h2] at h1
    have h4 : (vb + 1) + M * 2 ≡ vb + 1 [MOD M] := by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
    have h3 := h1.trans h4
    exact (Nat.ModEq.add_right_cancel' 1 h3).symm
