/-
  A prímcikk 4. tétele (a Lucas-prímek indexszabálya az invariáns két ágán) és az 5. tétel (prímkapu).
  Opus (Opus_R36), 2027-01-02. Cikk: Molnár G., 10.5281/zenodo.25871835.
  Kézi bizonyítás: 4. tétel Sol-6 (az indexszabály klasszikus, Somer–Křížek 2015); 5. tétel Dotti és Sol-6.
  Az 5. tétel 1. pontja a PrimLanc.lean-ben volt (kapu); itt a cikk p ≥ 17 alakjában is kimondjuk.
-/
import Mathlib
import Spek.PrimLanc

open Filter Topology Real
open Nat (fib)
open scoped goldenRatio

namespace LucasPrimKapu
open PrimLanc

/-- Lucas-számok: L(0) = 2, L(1) = 1, L(n+2) = L(n) + L(n+1) -/
def L : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => L n + L (n + 1)

lemma L_pos : ∀ n, 0 < L n
  | 0 => by simp [L]
  | 1 => by simp [L]
  | n + 2 => by have := L_pos n; simp only [L]; omega

lemma L_binet : ∀ n, (L n : ℝ) = φ^n + ψ^n
  | 0 => by norm_num [L]
  | 1 => by simp [L]
  | n + 2 => by
    simp only [L]; push_cast
    rw [L_binet n, L_binet (n+1), pow_add φ n 2, pow_add ψ n 2, goldenRatio_sq, goldenConj_sq]; ring

/-- az invariáns: L(n)² − 5F(n)² = 4(−1)ⁿ -/
theorem invarians (n : ℕ) : (L n : ℤ)^2 - 5 * (fib n : ℤ)^2 = 4 * (-1)^n := by
  have h : ((L n : ℝ))^2 - 5 * (fib n : ℝ)^2 = 4 * (-1)^n := by
    have h5 : √5^2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
    have h6 : √5 ≠ 0 := by positivity
    rw [L_binet, Real.coe_fib_eq, div_pow (φ^n - ψ^n) (√5) 2, h5, ← goldenRatio_mul_goldenConj, mul_pow]
    ring
  exact_mod_cast h

/-- L(m+2d) = L(d)·L(m+d) − (−1)^d·L(m) -/
lemma L_eltol (d m : ℕ) : (L (m + 2*d) : ℤ) = L d * L (m + d) - (-1)^d * L m := by
  have h : (L (m + 2*d) : ℝ) = L d * L (m + d) - (-1)^d * L m := by
    simp only [L_binet]
    rw [← goldenRatio_mul_goldenConj, mul_pow]
    ring
  exact_mod_cast h

/-- páratlan q-ra L(d) osztja L(dq)-t -/
lemma L_oszt (d : ℕ) : ∀ j, (L d : ℤ) ∣ L (d * (2*j+1))
  | 0 => by simp
  | j + 1 => by
    rw [show d * (2*(j+1)+1) = d*(2*j+1) + 2*d by ring, L_eltol]
    exact dvd_sub (dvd_mul_right _ _) ((L_oszt d j).mul_left _)

lemma L_no (n : ℕ) (hn : 1 ≤ n) : L n < L (n+1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  have := L_pos k
  simp only [L]; omega

lemma L_szigno {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : L a < L b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact (ih h).trans (L_no b (by omega))
    · rw [← h]; exact L_no a ha

/-- **4. TÉTEL, az indexszabály.** Ha n ≥ 4 és L(n) prím, akkor n páratlan prím vagy 2-hatvány. -/
theorem index_szabaly {n : ℕ} (hn : 4 ≤ n) (hp : (L n).Prime) :
    (n.Prime ∧ Odd n) ∨ ∃ k, n = 2^k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd n with ⟨k, hk⟩ | ⟨q, hq, ⟨d, hd⟩, hodd⟩
  · exact Or.inr ⟨k, hk⟩
  · left
    rcases Nat.lt_or_ge d 2 with h | h
    · have : d = 1 := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; omega
        · omega
      subst this
      rw [mul_one] at hd; subst hd; exact ⟨hq, hodd⟩
    · exfalso
      obtain ⟨j, hj⟩ := hodd
      have h1 : L d ∣ L n := by
        have := L_oszt d j
        rw [← hj, mul_comm d q, ← hd] at this
        exact_mod_cast this
      have h2 : 1 < L d := by
        have := L_szigno (a := 1) (b := d) le_rfl (by omega)
        simpa [L] using this
      have h3 : L d < L n := L_szigno (by omega) (by rw [hd]; nlinarith [hq.two_le, hq.one_lt])
      rcases hp.eq_one_or_self_of_dvd _ h1 with h4 | h4 <;> omega

/-- **4. TÉTEL, a két ág.** A +4 ágon (L² − 5F² = 4) csak 2-hatvány indexű, a −4 ágon csak páratlan
prím indexű Lucas-prím van (n ≥ 4). -/
theorem tetel_4 {n : ℕ} (hn : 4 ≤ n) (hp : (L n).Prime) :
    ((L n : ℤ)^2 - 5 * (fib n : ℤ)^2 = 4 → ∃ k, n = 2^k) ∧
    ((L n : ℤ)^2 - 5 * (fib n : ℤ)^2 = -4 → n.Prime ∧ Odd n) := by
  rw [invarians]
  rcases Nat.even_or_odd n with he | ho
  · refine ⟨fun _ => ?_, fun h => ?_⟩
    · rcases index_szabaly hn hp with h | h
      · exact absurd he (Nat.not_even_iff_odd.mpr h.2)
      · exact h
    · rw [he.neg_one_pow] at h; norm_num at h
  · refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [ho.neg_one_pow] at h; norm_num at h
    · rcases index_szabaly hn hp with h | ⟨k, hk⟩
      · exact h
      · exfalso
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at hk; omega
        · have : Even n := by rw [hk]; exact (Nat.even_pow.mpr ⟨even_two, h0.ne'⟩)
          exact (Nat.not_even_iff_odd.mpr ho) this

/-! ## 5. tétel -/

/-- p ≥ 17, p és H(p) prím (p lehet pillér is): p a kettőzés fölött áll, és p − H(p) = 2m − 4 (m = t + 4) -/
theorem tetel_5_1 {p : ℕ} (hp17 : 17 ≤ p) (pv : p.Prime) (pH : (Hc p).Prime) :
    ∃ t, 3 ≤ t ∧ fib (t+4) ≤ p ∧ p < fib (t+5) ∧ 2 * fib (t+3) < p ∧ p = Hc p + (2*t+4) := by
  obtain ⟨t, h1, h2⟩ := exists_turn p (by omega)
  have ht : 3 ≤ t := by
    by_contra hc
    have : fib (t+5) ≤ fib 7 := Nat.fib_mono (by omega)
    have h7 : fib 7 = 13 := by decide
    omega
  have hc := Hc_closed t p h1 h2
  have h13 := fib_13 ht
  have o1 := pv.eq_two_or_odd
  have o2 := pH.eq_two_or_odd
  have hne : 2 * fib (t+3) ≠ p := fun h => by omega
  split_ifs at hc with hi
  · exact ⟨t, ht, h1, h2, lt_of_le_of_ne hi hne, by omega⟩
  · exfalso; omega

lemma fib_hatvany : ∀ n, φ^n ≤ fib (n+2) ∧ (fib (n+1) : ℝ) ≤ φ^n := by
  have h : ∀ n, (φ^n ≤ fib (n+2) ∧ (fib (n+1) : ℝ) ≤ φ^n) ∧
      (φ^(n+1) ≤ fib (n+3) ∧ (fib (n+2) : ℝ) ≤ φ^(n+1)) := by
    intro n
    induction n with
    | zero =>
      have := goldenRatio_lt_two; have := one_lt_goldenRatio
      norm_num [Nat.fib_add_two]
      constructor <;> linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : φ^(n+1+1) = φ^n + φ^(n+1) := by rw [pow_succ, pow_succ, mul_assoc, ← pow_two, goldenRatio_sq]; ring
      have e1 : fib (n+1+3) = fib (n+2) + fib (n+3) := Nat.fib_add_two
      have e2 : fib (n+1+2) = fib (n+1) + fib (n+2) := Nat.fib_add_two
      have e1R : (fib (n+1+3) : ℝ) = fib (n+2) + fib (n+3) := by exact_mod_cast e1
      have e2R : (fib (n+1+2) : ℝ) = fib (n+1) + fib (n+2) := by exact_mod_cast e2
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih
      constructor <;> linarith
  exact fun n => (h n).1

/-- **5. TÉTEL (2), feltételes határérték.** Ha p(i) olyan prímek végtelenbe tartó sorozata, amelyekre
H(p(i)) is prím, akkor (p − H(p))/ln p → 2/ln φ. (Hogy van ilyen sorozat, nincs bizonyítva.) -/
theorem tetel_5_2 (p : ℕ → ℕ) (hlim : Tendsto p atTop atTop)
    (hp : ∀ i, (p i).Prime ∧ (Hc (p i)).Prime) :
    Tendsto (fun i => ((p i : ℝ) - Hc (p i)) / Real.log (p i)) atTop (𝓝 (2 / Real.log φ)) := by
  have hl : 0 < Real.log φ := Real.log_pos one_lt_goldenRatio
  have hlog : Tendsto (fun i => Real.log (p i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)
  have hc : Tendsto (fun i => 8 / Real.log (p i)) atTop (𝓝 0) := hlog.const_div_atTop 8
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [hlim.eventually_ge_atTop 17, hlog.eventually_gt_atTop 0] with i hi hpos
  obtain ⟨t, ht, h1, h2, -, h4⟩ := tetel_5_1 hi (hp i).1 (hp i).2
  have hpR : (0:ℝ) < p i := by exact_mod_cast (by omega : 0 < p i)
  have a1 : ((t:ℝ)+2) * Real.log φ ≤ Real.log (p i) := by
    have : φ^(t+2) ≤ p i := (fib_hatvany (t+2)).1.trans (by exact_mod_cast h1)
    have := Real.log_le_log (pow_pos goldenRatio_pos _) this
    rw [Real.log_pow] at this; push_cast at this; exact this
  have a2 : Real.log (p i) ≤ ((t:ℝ)+4) * Real.log φ := by
    have : (p i : ℝ) ≤ φ^(t+4) := le_trans (by exact_mod_cast h2.le) (fib_hatvany (t+4)).2
    have := Real.log_le_log hpR this
    rw [Real.log_pow] at this; push_cast at this; exact this
  have e : (p i : ℝ) - Hc (p i) = 2*t+4 := by
    have : (p i : ℝ) = Hc (p i) + (2*t+4) := by exact_mod_cast h4
    linarith
  rw [e, Real.norm_eq_abs, div_sub_div _ _ hpos.ne' hl.ne', abs_div, abs_of_pos (mul_pos hpos hl),
    div_le_div_iff₀ (mul_pos hpos hl) hpos]
  have : |(2*(t:ℝ)+4) * Real.log φ - Real.log (p i) * 2| ≤ 8 * Real.log φ := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith

/-- F mod 3 periódusa 8 -/
lemma fib_mod3 (n : ℕ) : fib n % 3 = fib (n % 8) % 3 := by
  have h : ∀ n, fib (n+8) % 3 = fib n % 3 := by
    intro n
    have := Nat.fib_add n 7
    rw [show n + 7 + 1 = n + 8 by ring] at this
    rw [this, show fib 7 = 13 by decide, show fib (7+1) = 21 by decide]; omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h8 | h8
    · rw [Nat.mod_eq_of_lt h8]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
      rw [h, ih k (by omega), Nat.add_mod_right]

lemma fib_mod2 (n : ℕ) : fib n % 2 = fib (n % 3) % 2 := by
  have h : ∀ n, fib (n+3) % 2 = fib n % 2 := by
    intro n
    have e1 : fib (n+3) = fib (n+1) + fib (n+2) := Nat.fib_add_two
    have e2 : fib (n+2) = fib n + fib (n+1) := Nat.fib_add_two
    omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h8 | h8
    · rw [Nat.mod_eq_of_lt h8]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h8
      rw [h, ih k (by omega), Nat.add_mod_right]

/-- **5. TÉTEL (3), a kettős Goldbach-tükör.** m ≥ 7, 2F(m−1) < p < q < F(m+1), p + q = F(m+2), d = 2m − 4.
Ha p, q, p − d, q − d mind prím, akkor m ≡ 7, 13 vagy 16 (mod 24); ekkor p − d = H(p), q − d = H(q), és
mindkét pár Goldbach-felbontás ugyanazzal a középponti különbséggel. -/
theorem tetel_5_3 {m p q : ℕ} (hm : 7 ≤ m) (h1 : 2 * fib (m-1) < p) (hpq : p < q) (h2 : q < fib (m+1))
    (hs : p + q = fib (m+2)) (pp : p.Prime) (pq : q.Prime)
    (pp' : (p - (2*m-4)).Prime) (pq' : (q - (2*m-4)).Prime) :
    (m % 24 = 7 ∨ m % 24 = 13 ∨ m % 24 = 16) ∧
    (p - (2*m-4)) + (q - (2*m-4)) = fib (m+2) - 2*(2*m-4) ∧
    (q - (2*m-4)) - (p - (2*m-4)) = q - p ∧
    Hc p = p - (2*m-4) ∧ Hc q = q - (2*m-4) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m-4, by omega⟩
  have ht : 3 ≤ t := by omega
  rw [show t + 4 - 1 = t + 3 by omega] at h1
  rw [show t + 4 + 1 = t + 5 by omega] at h2
  have h13 := fib_13 ht
  have hf : fib (t+4) ≤ 2 * fib (t+3) := by
    have : fib (t+4) = fib (t+2) + fib (t+3) := Nat.fib_add_two
    have : fib (t+2) ≤ fib (t+3) := Nat.fib_mono (by omega)
    omega
  have hbig : 2*t + 7 < 2 * fib (t+3) := by
    have : fib (t+4) = fib (t+2) + fib (t+3) := Nat.fib_add_two
    have : fib (t+2) < fib (t+3) := Nat.fib_lt_fib_succ (by omega)
    omega
  have cp := Hc_closed t p (by omega) (by omega)
  have cq := Hc_closed t q (by omega) (by omega)
  rw [ite_eq_left (by omega : 2 * fib (t+3) ≤ p)] at cp
  rw [ite_eq_left (by omega : 2 * fib (t+3) ≤ q)] at cq
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  have op := pp.eq_two_or_odd
  have oq := pq.eq_two_or_odd
  have h3 : ∀ x, x.Prime → 3 < x → x % 3 ≠ 0 := fun x hx h hx3 =>
    absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp (Nat.dvd_of_mod_eq_zero hx3)) (by omega)
  have a1 := h3 p pp (by omega)
  have a2 := h3 q pq (by omega)
  have a3 := h3 _ pp' (by omega)
  have a4 := h3 _ pq' (by omega)
  have e2 := fib_mod2 (t+4+2)
  have e3 := fib_mod3 (t+4+2)
  rw [← hs] at e2 e3
  have hm3 : (t+4) % 3 = 1 := by
    have h6 : (p + q) % 2 = 0 := by omega
    rw [h6] at e2
    have : (t+4+2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize hr : (t+4+2) % 3 = r at e2 this
    interval_cases r
    · omega
    · simp at e2
    · simp at e2
  have h7 : (p+q) % 3 = 1 := by omega
  rw [h7] at e3
  have : (t+4+2) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize hr : (t+4+2) % 8 = r at e3 this
  interval_cases r <;> simp [Nat.fib_add_two] at e3 <;> omega

/-- a cikk példája: m = 16, (1277, 1307) és (1249, 1279), mindkettő összege rendre 2584 és 2528 -/
theorem pelda_16 : (1277).Prime ∧ (1307).Prime ∧ (1249).Prime ∧ (1279).Prime ∧
    1277 + 1307 = fib 18 ∧ 2 * fib 15 < 1277 ∧ 1307 < fib 17 ∧ 1277 - (2*16-4) = 1249 ∧ 1307 - (2*16-4) = 1279 := by
  have a : fib 18 = 2584 := by decide +kernel
  have b : fib 15 = 610 := by decide +kernel
  have c : fib 17 = 1597 := by decide +kernel
  rw [a, b, c]; norm_num

end LucasPrimKapu

#print axioms LucasPrimKapu.tetel_4
#print axioms LucasPrimKapu.tetel_5_1
#print axioms LucasPrimKapu.tetel_5_2
#print axioms LucasPrimKapu.tetel_5_3
#print axioms LucasPrimKapu.pelda_16
