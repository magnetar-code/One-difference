import Spek.AranyszogInverz

namespace AranyszogInverz

open Real

/-- Az élességi példa: a Fibonacci-számok fele, lefelé kerekítve. -/
def xs (n : ℕ) : ℤ := ((Nat.fib (n+2) / 2 : ℕ) : ℤ)

lemma fib_par (k : ℕ) :
    Nat.fib (3*k) % 2 = 0 ∧ Nat.fib (3*k+1) % 2 = 1 ∧ Nat.fib (3*k+2) % 2 = 1 := by
  induction k with
  | zero => simp [Nat.fib_two]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e3 : Nat.fib (3*(k+1)) = Nat.fib (3*k+1) + Nat.fib (3*k+2) := by
      rw [show 3*(k+1) = (3*k+1) + 2 by ring, Nat.fib_add_two]
    have e4 : Nat.fib (3*(k+1)+1) = Nat.fib (3*k+2) + Nat.fib (3*(k+1)) := by
      rw [show 3*(k+1)+1 = (3*k+2) + 2 by ring, Nat.fib_add_two]; ring_nf
    have e5 : Nat.fib (3*(k+1)+2) = Nat.fib (3*(k+1)) + Nat.fib (3*(k+1)+1) := by
      rw [Nat.fib_add_two]
    refine ⟨by omega, by omega, by omega⟩

lemma cast_half (k : ℕ) : ((k / 2 : ℕ) : ℝ) = ((k : ℝ) - ((k % 2 : ℕ) : ℝ)) / 2 := by
  have h0 := Nat.div_add_mod k 2
  have h : ((2 * (k / 2) + k % 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h0
  push_cast at h; linarith

lemma e_xs (n : ℕ) : e xs n = -(goldenConj ^ (n+2)) / 2
    - (2 * ((Nat.fib (n+2) % 2 : ℕ) : ℝ) - ((Nat.fib (n+1+2) % 2 : ℕ) : ℝ)
       - r ^ 2 * (((Nat.fib (n+2+2) % 2 : ℕ) : ℝ) - ((Nat.fib (n+1+2) % 2 : ℕ) : ℝ))) / 2 := by
  unfold e X xs
  simp only [Int.cast_natCast]
  rw [cast_half, cast_half, cast_half]
  have hf : (Nat.fib (n+2+2) : ℝ) = Nat.fib (n+2) + Nat.fib (n+1+2) := by
    rw [show n+1+2 = (n+2)+1 by ring]; exact_mod_cast Nat.fib_add_two
  have hpsi := Real.fib_succ_sub_goldenRatio_mul_fib (n+2)
  have hgr : goldenRatio = 1 + r := by unfold r; ring
  rw [show n+1+2 = n+2+1 by ring] at *
  rw [hgr] at hpsi
  generalize goldenConj ^ (n+2) = P at *
  linear_combination (-r^2/2) * hf + (-1/2:ℝ) * hpsi + (-(Nat.fib (n+2) : ℝ)/2) * r_sq


lemma fib_mod2 (k : ℕ) : Nat.fib k % 2 = if k % 3 = 0 then 0 else 1 := by
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < 3 ∧ k = 3*q + j :=
    ⟨k/3, k%3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 3).symm⟩
  obtain ⟨h0, h1, h2⟩ := fib_par q
  interval_cases j
  · simp only [Nat.add_zero, h0]; rw [ite_eq_left (by omega)]
  · rw [h1, ite_eq_right (by omega)]
  · rw [h2, ite_eq_right (by omega)]

lemma fin_bound {P c : ℝ} (hc : |c| ≤ (1 + r) / 2) : |-P / 2 - c| ≤ (1 + r) / 2 + |P| / 2 := by
  calc |-P / 2 - c| = |(-P / 2) + (-c)| := by ring_nf
    _ ≤ |-P / 2| + |-c| := abs_add_le _ _
    _ = |P| / 2 + |c| := by rw [abs_neg, abs_div, abs_neg]; norm_num
    _ ≤ (1 + r) / 2 + |P| / 2 := by linarith

/-- Az élességi példában az eltérés legfeljebb φ/2 + |ψ|^(n+2)/2. -/
theorem e_xs_bound (n : ℕ) : |e xs n| ≤ goldenRatio / 2 + |goldenConj| ^ (n+2) / 2 := by
  have hgr : goldenRatio = 1 + r := by unfold r; ring
  have r0 := r_pos; have r1 := r_lt_one; have r2 := r_sq
  rw [e_xs, fib_mod2, fib_mod2, fib_mod2, hgr, ← abs_pow]
  obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, n = 3*m ∨ n = 3*m+1 ∨ n = 3*m+2 := ⟨n/3, by omega⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    apply fin_bound; push_cast
    rw [abs_le]; constructor <;> nlinarith
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    apply fin_bound; push_cast
    rw [abs_le]; constructor <;> nlinarith
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    apply fin_bound; push_cast
    rw [abs_le]; constructor <;> nlinarith

/-- Az élességi példában minden harmadik helyen sérül a Fibonacci-szabály. -/
theorem D_xs (m : ℕ) : D xs (3*m+2) = 1 := by
  unfold D xs
  show ((Nat.fib (3*m+6) / 2 : ℕ) : ℤ) - ((Nat.fib (3*m+5) / 2 : ℕ) : ℤ)
    - ((Nat.fib (3*m+4) / 2 : ℕ) : ℤ) = 1
  have h6 : Nat.fib (3*m+6) = Nat.fib (3*m+4) + Nat.fib (3*m+5) := Nat.fib_add_two
  have p4 := fib_mod2 (3*m+4); rw [ite_eq_right (by omega)] at p4
  have p5 := fib_mod2 (3*m+5); rw [ite_eq_right (by omega)] at p5
  have p6 := fib_mod2 (3*m+6); rw [ite_eq_left (by omega)] at p6
  omega

/-- Az élességi példa n ≥ 1-től szigorúan növekvő. -/
theorem xs_mono (n : ℕ) (hn : 1 ≤ n) : xs (n+1) < xs (n+2) := by
  unfold xs
  show ((Nat.fib (n+3) / 2 : ℕ) : ℤ) < ((Nat.fib (n+4) / 2 : ℕ) : ℤ)
  have h4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
  have h2 : Nat.fib 3 ≤ Nat.fib (n+2) := Nat.fib_mono (by omega)
  have h3 : Nat.fib 3 = 2 := rfl
  omega

/-- Az élességi példa nem válik Fibonacci-sorozattá. -/
theorem xs_nem_fib (N : ℕ) : ∃ n ≥ N, xs (n+2) ≠ xs (n+1) + xs n := by
  refine ⟨3*N+2, by omega, ?_⟩
  have := D_xs N
  unfold D at this; omega

/-- **Élesség.** Az élességi példában az eltérés limsup-ja legfeljebb φ/2 (minden ε > 0-ra egy indextől
|e_n| ≤ φ/2 + ε), de semmilyen M < φ/2 mellett nem marad egy indextől |e_n| ≤ M. -/
theorem eles_felso (ε : ℝ) (hε : 0 < ε) : ∃ N0, ∀ n ≥ N0, |e xs n| ≤ goldenRatio / 2 + ε := by
  have hψ0 : 0 ≤ |goldenConj| := abs_nonneg _
  have hψ1 : |goldenConj| < 1 := by
    rw [abs_lt]; exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 2 * ε) hψ1
  refine ⟨N0, fun n hn => ?_⟩
  have h1 := e_xs_bound n
  have h2 : |goldenConj| ^ (n+2) ≤ |goldenConj| ^ N0 :=
    pow_le_pow_of_le_one hψ0 hψ1.le (by omega)
  linarith

theorem eles_also (M : ℝ) (hM : M < goldenRatio / 2) :
    ¬ ∃ N0, ∀ n ≥ N0, |e xs n| ≤ M := by
  rintro ⟨N0, hN0⟩
  obtain ⟨N, hN⟩ := inverz xs (max N0 1) M hM
    (fun n hn => xs_mono n (le_of_max_le_right hn))
    (fun n hn => hN0 n (le_of_max_le_left hn))
  obtain ⟨n, hn, hne⟩ := xs_nem_fib N
  exact hne (hN n hn)

end AranyszogInverz
