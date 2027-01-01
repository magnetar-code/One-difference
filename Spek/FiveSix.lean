import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp

/-!
# Where `1 ± √5` comes from at six residues

C. J. Tully found that the recurrence for the six-residue GOLDWALK loses an order at the marker
values `1 ± √5`. This file derives these values from the doubling map. The splitting of the
residues into `0`, `3` and the other four, and the determinant, are due to Dotti (OpenAI).
The model is Tully's; Lean proofs by Opus (Anthropic), with Gábor Molnár, December 2026.

* `lift_apply`: for `n = 2m`, `m` odd, the weighted step matrix acts on the classes
  `{0}`, `{m}`, `rest` by the 3×3 matrix `quot`.
* `det_quot`, `det_six`: its determinant is `-(q² - 2q - (n-2))`; at `n = 6`, `-(q² - 2q - 4)`.
* `singular_iff`: it kills a nonzero class vector exactly when `q = 1 ± √(n-1)`.
  At `n = 6` this is `1 ± √5` (`six_golden`): the `5` is `n - 1`.
* `recurrence_six`: the order-four recurrence of the weighted walks, whose last coefficient is
  `det quot`; `order_drops_six`: at `1 ± √5` a recurrence of order three remains.
* `coincidence`: the quadratic of the five-residue walk and that of the six-residue walk agree,
  and `5, 6` is the only such pair.
* `mirror_five`, `mirror_only_five`, `bridge`: the reason. At five residues, and only there, the
  allowed targets are the mirror images of the forbidden ones; hence the singular vectors at six
  residues are, for every `q`, the mirror-symmetric modes of the unmarked five-residue walk.
* `kernel_nonzero_iff`: at six residues the step matrix is singular exactly at `0` and `1 ± √5`.
* `general_bridge`, `up_injective`: for every `n = 2m`, `m` odd, the singular vectors at `2m`
  residues are the modes of the forbidden steps on `m` residues.
* `five_six_unique`: the growth factor of the unmarked walks on `N` residues, used as a marker
  weight on `n` residues, gives a singular step matrix only for `N = 5`, `n = 6`.
-/

open Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace GoldwalkSix

/-- One step from `i` to `j` with marker weight `q`: increment `0` is forbidden, the marked step
(increment equal to the current residue) has weight `q`, every other step weight `1`. -/
noncomputable def step {n : ℕ} (q : ℝ) (i j : ZMod n) : ℝ :=
  if j - i = 0 then 0 else if j - i = i then q else 1

/-- The function with value `a` at `0`, `b` at `m`, and `c` elsewhere. -/
noncomputable def lift {n : ℕ} (m : ℕ) (a b c : ℝ) (i : ZMod n) : ℝ :=
  if i = 0 then a else if i = (m : ZMod n) then b else c

/-- The 3×3 matrix on the classes `{0}`, `{m}`, `rest`. -/
def quot (n q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, n - 2; q, 0, n - 2; 1, 1, n - 4 + q]

theorem det_quot (n q : ℝ) : (quot n q).det = -(q^2 - 2*q - (n - 2)) := by
  rw [quot, Matrix.det_fin_three]; simp; ring

theorem det_six (q : ℝ) : (quot 6 q).det = -(q^2 - 2*q - 4) := by
  rw [det_quot]; ring

theorem step_sum {n : ℕ} [NeZero n] (q : ℝ) (v : ZMod n → ℝ) (i : ZMod n) :
    ∑ j, step q i j * v j =
      if i = 0 then (∑ j, v j) - v 0 else (∑ j, v j) - v i - (1 - q) * v (i + i) := by
  have key : ∀ j : ZMod n, step q i j * v j =
      v j - (if j = i then v j else 0) -
        (if i = 0 then 0 else (1 - q) * (if j = i + i then v j else 0)) := by
    intro j
    by_cases h1 : j = i
    · subst h1
      by_cases h0 : j = 0
      · simp [step, h0]
      · simp [step, h0]
    · have h2 : j - i ≠ 0 := sub_ne_zero.mpr h1
      by_cases h0 : i = 0
      · subst h0; simp [step, h1]
      · by_cases h3 : j = i + i
        · have h4 : j - i = i := by rw [h3]; ring
          simp only [step, h2, h4, h1, h0, ite_false, ite_true]; rw [ite_eq_left h3]; ring
        · have h4 : j - i ≠ i := fun h => h3 (sub_eq_iff_eq_add.mp h)
          simp [step, h1, h2, h0, h3, h4]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  by_cases h0 : i = 0
  · simp [h0]
  · simp [h0, ← Finset.mul_sum]

section TwiceOdd
variable {n m : ℕ} [NeZero n]

theorem m_ne_zero (hn : n = 2 * m) (hm : Odd m) : (m : ZMod n) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd hm.pos h
  have := hm.pos
  omega

theorem double_m (hn : n = 2 * m) : (m : ZMod n) + m = 0 := by
  have : ((2 * m : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  push_cast at this; linear_combination this

theorem double_ne (hn : n = 2 * m) (hm : Odd m) (i : ZMod n) (h0 : i ≠ 0) (h1 : i ≠ m) :
    i + i ≠ 0 ∧ i + i ≠ m := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ (k : ZMod n) = i := ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
  constructor
  · intro h
    have h2 : ((k + k : ℕ) : ZMod n) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at h2
    obtain ⟨t, ht⟩ := h2
    have ht2 : k = m * t := by rw [hn] at ht; nlinarith
    have : t < 2 := by
      by_contra hc; push Not at hc
      have := Nat.mul_le_mul_left m hc
      omega
    interval_cases t
    · exact h0 (by rw [ht2]; simp)
    · exact h1 (by rw [ht2, mul_one])
  · intro h
    have h2 : ((k + k : ℕ) : ZMod n) = (m : ℕ) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff] at h2
    have h3 := (h2.of_dvd ⟨m, hn⟩ : k + k ≡ m [MOD 2])
    have h4 := Nat.odd_iff.mp hm
    unfold Nat.ModEq at h3
    omega

theorem sum_lift (hn : n = 2 * m) (hm : Odd m) (a b c : ℝ) :
    ∑ j : ZMod n, lift m a b c j = a + b + ((n:ℝ) - 2) * c := by
  have hmz := m_ne_zero hn hm
  have key : ∀ j : ZMod n, lift m a b c j =
      c + (if j = 0 then a - c else 0) + (if j = (m : ZMod n) then b - c else 0) := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp [lift, hmz.symm]
    · by_cases h1 : j = m
      · simp [lift, h1, hmz]
      · simp [lift, h0, h1]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [ZMod.card]; ring

/-- The weighted step matrix acts on class functions through `quot n q`. -/
theorem lift_apply (hn : n = 2 * m) (hm : Odd m) (q a b c : ℝ) (i : ZMod n) :
    ∑ j, step q i j * lift m a b c j =
      lift m (b + ((n:ℝ) - 2) * c) (q * a + ((n:ℝ) - 2) * c)
        (a + b + ((n:ℝ) - 4 + q) * c) i := by
  have hmz := m_ne_zero hn hm
  rw [step_sum, sum_lift hn hm]
  by_cases h0 : i = 0
  · subst h0; simp [lift]; ring
  · by_cases h1 : i = m
    · subst h1; rw [double_m hn]; simp [lift, hmz]; ring
    · obtain ⟨h2, h3⟩ := double_ne hn hm i h0 h1
      simp [lift, h0, h1, h2, h3]; ring

/-- A nonzero class function is killed by the step matrix exactly at `q = 1 ± √(n-1)`. -/
theorem singular_iff (hn : n = 2 * m) (hm : Odd m) (h6 : 6 ≤ n) (q : ℝ) :
    (∃ a b c : ℝ, (a, b, c) ≠ (0, 0, 0) ∧
        ∀ i : ZMod n, ∑ j, step q i j * lift m a b c j = 0) ↔
      q = 1 + √((n:ℝ) - 1) ∨ q = 1 - √((n:ℝ) - 1) := by
  have hn6 : (6:ℝ) ≤ n := by exact_mod_cast h6
  have hs : √((n:ℝ) - 1)^2 = n - 1 := Real.sq_sqrt (by linarith)
  have hmz := m_ne_zero hn hm
  have quad : q^2 - 2*q - ((n:ℝ) - 2) = 0 ↔
      q = 1 + √((n:ℝ) - 1) ∨ q = 1 - √((n:ℝ) - 1) := by
    constructor
    · intro h
      have : (q - 1 - √((n:ℝ) - 1)) * (q - 1 + √((n:ℝ) - 1)) = 0 := by linear_combination h - hs
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> linear_combination hs
  rw [← quad]
  constructor
  · rintro ⟨a, b, c, hne, h⟩
    have e0 := h 0
    have e1 := h m
    have h2 : (1 : ZMod n) ≠ 0 := by
      have : ((1:ℕ) : ZMod n) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd one_pos hd; omega
      simpa using this
    have h3 : (1 : ZMod n) ≠ m := by
      have : ((1:ℕ) : ZMod n) ≠ (m : ℕ) := by
        rw [Ne, ZMod.natCast_eq_natCast_iff]; intro hd
        have := Nat.ModEq.eq_of_lt_of_lt hd (by omega) (by omega)
        omega
      simpa using this
    have e2 := h 1
    rw [lift_apply hn hm] at e0 e1 e2
    simp only [lift, ite_true, hmz, h2, h3, ite_false] at e0 e1 e2
    by_cases hc : c = 0
    · exfalso; apply hne
      subst hc
      have hb : b = 0 := by linarith
      have ha : a = 0 := by linarith
      rw [ha, hb]
    · apply mul_left_cancel₀ hc
      linear_combination q * e2 - e1 - q * e0
  · intro h
    refine ⟨-((n:ℝ) - 4 + q) + ((n:ℝ) - 2), -((n:ℝ) - 2), 1, ?_, fun i => ?_⟩
    · simp
    · rw [lift_apply hn hm]
      simp only [lift]
      split_ifs
      · ring
      · linear_combination -h
      · ring

end TwiceOdd

/-- `1 + √5 = 2φ` and `1 - √5 = -2/φ`. -/
theorem two_phi : 1 + √5 = 2 * ((1 + √5)/2) ∧ 1 - √5 = -2 / ((1 + √5)/2) := by
  have h : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  refine ⟨by ring, ?_⟩
  rw [eq_div_iff (by positivity)]; linear_combination (-1/2) * h

/-- **Six residues.** The step matrix is singular on the classes exactly at `1 ± √5`. -/
theorem six_golden (q : ℝ) :
    (∃ a b c : ℝ, (a, b, c) ≠ (0, 0, 0) ∧
        ∀ i : ZMod 6, ∑ j, step q i j * lift 3 a b c j = 0) ↔ q = 1 + √5 ∨ q = 1 - √5 := by
  have := singular_iff (n := 6) (m := 3) rfl (by decide) le_rfl q
  norm_num at this ⊢
  exact this

/-! ## The recurrence at six residues -/

/-- Weighted number of walks of length `L` from `i` to `1` on six residues; at `i = 1` this is
Tully's `H_L(q)`. -/
noncomputable def H (q : ℝ) : ℕ → ZMod 6 → ℝ
  | 0, i => if i = 1 then 1 else 0
  | L + 1, i => ∑ j, step q i j * H q L j

theorem sum6 (f : ZMod 6 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
  Fin.sum_univ_six f

theorem H_succ (q : ℝ) (L : ℕ) :
    H q (L+1) 0 = H q L 1 + H q L 2 + H q L 3 + H q L 4 + H q L 5 ∧
    H q (L+1) 1 = H q L 0 + q * H q L 2 + H q L 3 + H q L 4 + H q L 5 ∧
    H q (L+1) 2 = H q L 0 + H q L 1 + H q L 3 + q * H q L 4 + H q L 5 ∧
    H q (L+1) 3 = q * H q L 0 + H q L 1 + H q L 2 + H q L 4 + H q L 5 ∧
    H q (L+1) 4 = H q L 0 + H q L 1 + q * H q L 2 + H q L 3 + H q L 5 ∧
    H q (L+1) 5 = H q L 0 + H q L 1 + H q L 2 + H q L 3 + q * H q L 4 := by
  have e : ∀ i j : ZMod 6, step q i j =
      if j = i then 0 else if j = i + i ∧ i ≠ 0 then q else 1 := by
    intro i j
    have h1 : j - i = 0 ↔ j = i := sub_eq_zero
    have h2 : j - i = i ↔ j = i + i := sub_eq_iff_eq_add
    simp only [step, h1, h2]
    by_cases a : j = i
    · simp [a]
    · by_cases b : i = 0
      · subst b; simp [a]
      · simp [a, b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [H, sum6]; simp only [e]
    simp (decide := true) only [ite_true, ite_false]
    ring

/-- The order-four recurrence, for every start `i` and every marker `q`. Its last coefficient is
`det (quot 6 q)`. -/
theorem recurrence_six (q : ℝ) (L : ℕ) (i : ZMod 6) :
    H q (L+4) i = (q+1) * H q (L+3) i + (2*q+10) * H q (L+2) i
      + (-q^2+3*q+12) * H q (L+1) i + (quot 6 q).det * H q L i := by
  rw [det_six]
  induction L generalizing i with
  | zero =>
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H_succ q 0
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := H_succ q 1
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := H_succ q 2
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := H_succ q 3
    have z0 : H q 0 0 = 0 := by simp (decide := true) [H]
    have z1 : H q 0 1 = 1 := by simp [H]
    have z2 : H q 0 2 = 0 := by simp (decide := true) [H]
    have z3 : H q 0 3 = 0 := by simp (decide := true) [H]
    have z4 : H q 0 4 = 0 := by simp (decide := true) [H]
    have z5 : H q 0 5 = 0 := by simp (decide := true) [H]
    simp only [zero_add] at *
    norm_num at a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 d0 d1 d2 d3 d4 d5
    fin_cases i
    · show H q 4 0 = (q+1) * H q 3 0 + (2*q+10) * H q 2 0 + (-q^2+3*q+12) * H q 1 0 + _ * H q 0 0
      simp only [d0, c0, c1, c2, c3, c4, c5, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5,
        z0, z1, z2, z3, z4, z5]; ring
    · show H q 4 1 = (q+1) * H q 3 1 + (2*q+10) * H q 2 1 + (-q^2+3*q+12) * H q 1 1 + _ * H q 0 1
      simp only [d1, c0, c1, c2, c3, c4, c5, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5,
        z0, z1, z2, z3, z4, z5]; ring
    · show H q 4 2 = (q+1) * H q 3 2 + (2*q+10) * H q 2 2 + (-q^2+3*q+12) * H q 1 2 + _ * H q 0 2
      simp only [d2, c0, c1, c2, c3, c4, c5, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5,
        z0, z1, z2, z3, z4, z5]; ring
    · show H q 4 3 = (q+1) * H q 3 3 + (2*q+10) * H q 2 3 + (-q^2+3*q+12) * H q 1 3 + _ * H q 0 3
      simp only [d3, c0, c1, c2, c3, c4, c5, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5,
        z0, z1, z2, z3, z4, z5]; ring
    · show H q 4 4 = (q+1) * H q 3 4 + (2*q+10) * H q 2 4 + (-q^2+3*q+12) * H q 1 4 + _ * H q 0 4
      simp only [d4, c0, c1, c2, c3, c4, c5, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5,
        z0, z1, z2, z3, z4, z5]; ring
    · show H q 4 5 = (q+1) * H q 3 5 + (2*q+10) * H q 2 5 + (-q^2+3*q+12) * H q 1 5 + _ * H q 0 5
      simp only [d5, c0, c1, c2, c3, c4, c5, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5,
        z0, z1, z2, z3, z4, z5]; ring
  | succ L ih =>
    have s : ∀ K, H q (K+1) i = ∑ j, step q i j * H q K j := fun K => rfl
    rw [show L + 1 + 4 = (L+4) + 1 by ring, show L + 1 + 3 = (L+3) + 1 by ring,
      show L + 1 + 2 = (L+2) + 1 by ring, s, s, s, s, s, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j]; ring

/-- At `q = 1 ± √5` the recurrence loses its last term, and an order-three recurrence remains. -/
theorem order_drops_six {q : ℝ} (hq : q = 1 + √5 ∨ q = 1 - √5) (L : ℕ) (i : ZMod 6) :
    H q (L+4) i = (q+1) * H q (L+3) i + (2*q+10) * H q (L+2) i
      + (-q^2+3*q+12) * H q (L+1) i := by
  have h5 : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  have hd : (quot 6 q).det = 0 := by
    rw [det_six]; rcases hq with h | h <;> rw [h] <;> linear_combination -h5
  rw [recurrence_six, hd]; ring

/-- The recurrence polynomial at six residues is `x + 1` times the characteristic polynomial of
the class matrix `quot 6 q`. -/
theorem recurrence_poly (q x : ℝ) :
    (x + 1) * (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - quot 6 q).det
      = x^4 - (q+1)*x^3 - (2*q+10)*x^2 - (-q^2+3*q+12)*x - (quot 6 q).det := by
  rw [det_six, quot, Matrix.det_fin_three]
  simp [Matrix.one_apply]
  ring

/-- At `q = 1 ± √5` the order-three recurrence fails at length `3`, by exactly `1`. -/
theorem order_three_fails {q : ℝ} (hq : q = 1 + √5 ∨ q = 1 - √5) :
    H q 3 1 = (q+1) * H q 2 1 + (2*q+10) * H q 1 1 + (-q^2+3*q+12) * H q 0 1 + 1 := by
  have h5 : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  have hd : q^2 - 2*q - 4 = 0 := by rcases hq with h | h <;> rw [h] <;> linear_combination h5
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H_succ q 0
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := H_succ q 1
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := H_succ q 2
  have z0 : H q 0 0 = 0 := by simp (decide := true) [H]
  have z1 : H q 0 1 = 1 := by simp [H]
  have z2 : H q 0 2 = 0 := by simp (decide := true) [H]
  have z3 : H q 0 3 = 0 := by simp (decide := true) [H]
  have z4 : H q 0 4 = 0 := by simp (decide := true) [H]
  have z5 : H q 0 5 = 0 := by simp (decide := true) [H]
  simp only [zero_add] at *
  norm_num at a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5
  simp only [c1, b0, b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5, z0, z1, z2, z3, z4, z5]
  linear_combination hd

/-! ## Why it meets the five-residue walk -/

/-- For odd `n` the unmarked growth factor is a root of `x² - (n-3)x - (n-1)`; for `k = 2m`, `m`
odd, the singular markers are the roots of `x² - 2x - (k-2)`. The two quadratics are equal only
for `n = 5` and `k = 6`. -/
theorem coincidence (n k : ℝ) :
    (∀ x : ℝ, x^2 - (n-3)*x - (n-1) = x^2 - 2*x - (k-2)) ↔ n = 5 ∧ k = 6 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ x; ring

/-- The next case is not golden: at ten residues the singular markers are `4` and `-2`. -/
theorem ten_not_golden (q : ℝ) :
    (∃ a b c : ℝ, (a, b, c) ≠ (0, 0, 0) ∧
        ∀ i : ZMod 10, ∑ j, step q i j * lift 5 a b c j = 0) ↔ q = 4 ∨ q = -2 := by
  have h := singular_iff (n := 10) (m := 5) rfl (by decide) (by norm_num) q
  have h9 : √(((10:ℕ):ℝ) - 1) = 3 := by
    rw [show (((10:ℕ):ℝ) - 1) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h9] at h
  norm_num at h ⊢
  exact h

/-! ## The common reason: a mirror

On five residues the allowed nonzero targets of `i` are the mirror images `-i`, `-2i` of the two
forbidden ones, `i` and `2i`. This happens for no other `n ≥ 5` (`mirror_only_five`). So on
functions with `u (-i) = u i` the unmarked five-residue walk moves along the forbidden steps,
and these are the steps that govern the singular vectors at six residues. -/

theorem mirror_five : ∀ i : ZMod 5, i ≠ 0 →
    ∀ j : ZMod 5, (j ≠ 0 ∧ j ≠ i ∧ j ≠ i + i) ↔ (j = -i ∨ j = -(i + i)) := by decide

theorem mirror_only_five {n : ℕ} (hn : 5 ≤ n)
    (h : ∀ j : ZMod n, (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 1 + 1) → (j = -1 ∨ j = -(1 + 1))) : n = 5 := by
  have cast : ∀ a : ℕ, 0 < a → a < n → ((a : ℕ) : ZMod n) ≠ 0 := by
    intro a h0 h1 h2
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd h0 h2) (by omega)
  have c1 := cast 1 (by omega) (by omega)
  have c2 := cast 2 (by omega) (by omega)
  have c3 := cast 3 (by omega) (by omega)
  have c4 := cast 4 (by omega) (by omega)
  push_cast at c1 c2 c3 c4
  rcases h 3 ⟨c3, fun e => c2 (by linear_combination e), fun e => c1 (by linear_combination e)⟩
    with e | e
  · exact absurd (by linear_combination e : (4 : ZMod n) = 0) c4
  · by_contra hne
    exact cast 5 (by omega) (by omega) (by push_cast; linear_combination e)

theorem sum5 (f : ZMod 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

theorem step_eq {n : ℕ} (q : ℝ) (i j : ZMod n) : step q i j =
    if j = i then 0 else if j = i + i ∧ i ≠ 0 then q else 1 := by
  have h1 : j - i = 0 ↔ j = i := sub_eq_zero
  have h2 : j - i = i ↔ j = i + i := sub_eq_iff_eq_add
  simp only [step, h1, h2]
  by_cases a : j = i
  · simp [a]
  · by_cases b : i = 0
    · subst b; simp [a]
    · simp [a, b]

/-- `u` is a mode of the unmarked five-residue walk with eigenvalue `q`, symmetric under the
mirror `i ↦ -i`. -/
def SymMode (q : ℝ) (u : ZMod 5 → ℝ) : Prop :=
  (∀ i, u (-i) = u i) ∧ ∀ i, ∑ j, step 0 i j * u j = q * u i

/-- `v` is killed by the six-residue step matrix with marker weight `q`. -/
def Kernel (q : ℝ) (v : ZMod 6 → ℝ) : Prop := ∀ i, ∑ j, step q i j * v j = 0

/-- From five residues to six. -/
def toSix (q : ℝ) (u : ZMod 5 → ℝ) : ZMod 6 → ℝ := ![-u 0, u 2, u 1, -(q * u 0), u 2, u 1]

/-- From six residues to five. -/
def toFive (v : ZMod 6 → ℝ) : ZMod 5 → ℝ := ![-v 0, v 2, v 4, v 4, v 2]

theorem kernel_iff (q : ℝ) (v : ZMod 6 → ℝ) : Kernel q v ↔
    v 1 + v 2 + v 3 + v 4 + v 5 = 0 ∧ v 0 + q * v 2 + v 3 + v 4 + v 5 = 0 ∧
    v 0 + v 1 + v 3 + q * v 4 + v 5 = 0 ∧ q * v 0 + v 1 + v 2 + v 4 + v 5 = 0 ∧
    v 0 + v 1 + q * v 2 + v 3 + v 5 = 0 ∧ v 0 + v 1 + v 2 + v 3 + q * v 4 = 0 := by
  have a : ∀ i, ∑ j, step q i j * v j = step q i 0 * v 0 + step q i 1 * v 1 + step q i 2 * v 2
      + step q i 3 * v 3 + step q i 4 * v 4 + step q i 5 * v 5 := fun i => sum6 _
  have all : ∀ P : ZMod 6 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
    intro P
    refine ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, fun ⟨h0, h1, h2, h3, h4, h5⟩ i => ?_⟩
    fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  rw [Kernel, all]
  simp only [a]
  simp only [step_eq]
  simp (decide := true) only [ite_true, ite_false, zero_mul, one_mul, zero_add, add_zero]

theorem symMode_iff (q : ℝ) (u : ZMod 5 → ℝ) : SymMode q u ↔
    (u 4 = u 1 ∧ u 3 = u 2) ∧ 2 * u 1 + 2 * u 2 = q * u 0 ∧
    u 0 + u 1 + u 2 = q * u 1 ∧ u 0 + u 1 + u 2 = q * u 2 := by
  have a : ∀ i, ∑ j, step 0 i j * u j = step 0 i 0 * u 0 + step 0 i 1 * u 1 + step 0 i 2 * u 2
      + step 0 i 3 * u 3 + step 0 i 4 * u 4 := fun i => sum5 _
  have all : ∀ P : ZMod 5 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
    intro P
    refine ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i => ?_⟩
    fin_cases i
    exacts [h0, h1, h2, h3, h4]
  have n1 : (-1 : ZMod 5) = 4 := by decide
  have n2 : (-2 : ZMod 5) = 3 := by decide
  have n3 : (-3 : ZMod 5) = 2 := by decide
  have n4 : (-4 : ZMod 5) = 1 := by decide
  rw [SymMode, all, all]
  simp only [a, neg_zero, n1, n2, n3, n4]
  simp only [step_eq]
  simp (decide := true) only [ite_true, ite_false, zero_mul, one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨⟨-, h1, h2, -, -⟩, e0, e1, e2, -, -⟩
    refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, e0, e1, e2⟩
    refine ⟨⟨trivial, h1, h2, h2.symm, h1.symm⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | linarith | (rw [h1]; linarith) | (rw [h2]; linarith)

/-- **The bridge.** For every marker `q`, the vectors killed at six residues are exactly the
symmetric modes of the unmarked five-residue walk with eigenvalue `q`, carried over by `toSix`. -/
theorem bridge (q : ℝ) (v : ZMod 6 → ℝ) :
    Kernel q v ↔ ∃ u, SymMode q u ∧ v = toSix q u := by
  constructor
  · intro h
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (kernel_iff q v).mp h
    have h1 : v 1 = v 4 := by linarith
    have h5 : v 5 = v 2 := by linarith
    refine ⟨toFive v, (symMode_iff q _).mpr ?_, ?_⟩
    · show (v 2 = v 2 ∧ v 4 = v 4) ∧ 2 * v 2 + 2 * v 4 = q * -v 0 ∧
        -v 0 + v 2 + v 4 = q * v 2 ∧ -v 0 + v 2 + v 4 = q * v 4
      refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_⟩ <;> linarith
    · funext i
      fin_cases i
      · show v 0 = - -v 0; ring
      · show v 1 = v 4; exact h1
      · show v 2 = v 2; rfl
      · show v 3 = -(q * -v 0); linarith
      · show v 4 = v 4; rfl
      · show v 5 = v 2; exact h5
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨-, e0, e1, e2⟩ := (symMode_iff q u).mp hu
    rw [kernel_iff]
    show u 2 + u 1 + -(q * u 0) + u 2 + u 1 = 0 ∧ -u 0 + q * u 1 + -(q * u 0) + u 2 + u 1 = 0 ∧
      -u 0 + u 2 + -(q * u 0) + q * u 2 + u 1 = 0 ∧ q * -u 0 + u 2 + u 1 + u 2 + u 1 = 0 ∧
      -u 0 + u 2 + q * u 1 + -(q * u 0) + u 1 = 0 ∧
      -u 0 + u 2 + u 1 + -(q * u 0) + q * u 2 = 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The bridge loses nothing: `toFive` undoes `toSix` on symmetric modes. -/
theorem toFive_toSix (q : ℝ) (u : ZMod 5 → ℝ) (hu : SymMode q u) : toFive (toSix q u) = u := by
  obtain ⟨⟨h4, h3⟩, -⟩ := (symMode_iff q u).mp hu
  funext i
  fin_cases i
  · show - -u 0 = u 0; ring
  · rfl
  · rfl
  · show u 2 = u 3; exact h3.symm
  · show u 1 = u 4; exact h4.symm

/-- Six residues: the step matrix is singular exactly at `q = 0` and `q = 1 ± √5`. -/
theorem kernel_nonzero_iff (q : ℝ) :
    (∃ v, v ≠ 0 ∧ Kernel q v) ↔ q = 0 ∨ q = 1 + √5 ∨ q = 1 - √5 := by
  have h5 : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨v, hv, hk⟩
    obtain ⟨u, hu, rfl⟩ := (bridge q v).mp hk
    obtain ⟨⟨h4, h3⟩, e0, e1, e2⟩ := (symMode_iff q u).mp hu
    by_cases hq : q = 0
    · exact Or.inl hq
    · right
      have h12 : u 1 = u 2 := mul_left_cancel₀ hq (by linarith)
      have key : (q^2 - 2*q - 4) * u 1 = 0 := by
        rw [← h12] at e0 e1; linear_combination (-q) * e1 - e0
      rcases mul_eq_zero.mp key with h | h
      · have : (q - 1 - √5) * (q - 1 + √5) = 0 := by linear_combination h - h5
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      · exfalso; apply hv
        have h2 : u 2 = 0 := by rw [← h12]; exact h
        have h0 : u 0 = 0 := by rw [h, h2] at e1; linarith
        funext i; fin_cases i
        · show -u 0 = 0; linarith
        · show u 2 = 0; exact h2
        · show u 1 = 0; exact h
        · show -(q * u 0) = 0; rw [h0]; ring
        · show u 2 = 0; exact h2
        · show u 1 = 0; exact h
  · have good : ∀ q : ℝ, q^2 - 2*q - 4 = 0 → ∃ v, v ≠ 0 ∧ Kernel q v := by
      intro q h
      refine ⟨![-(q-2), 1, 1, -(q*(q-2)), 1, 1], ?_, ?_⟩
      · intro e; have := congrFun e 1; exact one_ne_zero this
      · refine (kernel_iff q _).mpr ?_
        show 1 + 1 + -(q*(q-2)) + 1 + 1 = (0:ℝ) ∧ -(q-2) + q*1 + -(q*(q-2)) + 1 + 1 = (0:ℝ) ∧
          -(q-2) + 1 + -(q*(q-2)) + q*1 + 1 = (0:ℝ) ∧ q * -(q-2) + 1 + 1 + 1 + 1 = (0:ℝ) ∧
          -(q-2) + 1 + q*1 + -(q*(q-2)) + 1 = (0:ℝ) ∧ -(q-2) + 1 + 1 + -(q*(q-2)) + q*1 = (0:ℝ)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linear_combination -h
    rintro (h | h | h)
    · subst h
      refine ⟨![0, -1, 1, 0, -1, 1], ?_, ?_⟩
      · intro e; have := congrFun e 2; exact one_ne_zero this
      · refine (kernel_iff 0 _).mpr ?_
        show -1 + 1 + 0 + -1 + 1 = (0:ℝ) ∧ 0 + 0*1 + 0 + -1 + 1 = (0:ℝ) ∧
          0 + -1 + 0 + 0 * -1 + 1 = (0:ℝ) ∧ 0*0 + -1 + 1 + -1 + 1 = (0:ℝ) ∧
          0 + -1 + 0*1 + 0 + 1 = (0:ℝ) ∧ 0 + -1 + 1 + 0 + 0 * -1 = (0:ℝ)
        norm_num
    · exact good q (by rw [h]; linear_combination h5)
    · exact good q (by rw [h]; linear_combination h5)

/-! ## The general case `n = 2m`, `m` odd

The kernel at `2m` residues lives on `m` residues. For `k ≠ 0` a vertex receives from the hub
`0`, from `k` and from `2k`: these are the forbidden steps. -/

section General
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- `v` is killed by the step matrix with marker weight `q`, at any number of residues. -/
def KernelN (q : ℝ) (v : ZMod n → ℝ) : Prop := ∀ i, ∑ j, step q i j * v j = 0

/-- `g` is a mode with eigenvalue `q` of the forbidden steps on `m` residues. -/
def ForbMode (q : ℝ) (g : ZMod m → ℝ) : Prop :=
  2 * ∑ k, (if k = 0 then 0 else g k) = q * g 0 ∧
  ∀ k : ZMod m, k ≠ 0 → g 0 + g k + g (k + k) = q * g (k + k)

/-- Reduction from `2m` to `m` residues. -/
def red (hn : n = 2 * m) : ZMod n →+* ZMod m := ZMod.castHom ⟨2, by omega⟩ (ZMod m)

/-- From `m` residues to `2m`. -/
noncomputable def up (hn : n = 2 * m) (q : ℝ) (g : ZMod m → ℝ) (i : ZMod n) : ℝ :=
  if i = 0 then -g 0 else if i = (m : ZMod n) then -(q * g 0) else g (red hn i)

theorem red_nat (hn : n = 2 * m) (k : ℕ) : red hn (k : ZMod n) = (k : ZMod m) := map_natCast _ k

theorem red_eq_zero (hn : n = 2 * m) (i : ZMod n) : red hn i = 0 ↔ i = 0 ∨ i = (m : ZMod n) := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ (k : ZMod n) = i :=
      ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
    rw [red_nat, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨t, rfl⟩ := h
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have : t < 2 := by
      by_contra hc; push Not at hc
      have := Nat.mul_le_mul_left m hc
      omega
    interval_cases t
    · left; simp
    · right; simp
  · rintro (h | h)
    · rw [h, map_zero]
    · rw [h, red_nat, ZMod.natCast_self]

theorem m_ne (hn : n = 2 * m) : (m : ZMod n) ≠ 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd hm h
  omega

theorem red_surj (hn : n = 2 * m) (k : ZMod m) : red hn ((k.val : ℕ) : ZMod n) = k := by
  rw [red_nat, ZMod.natCast_zmod_val]

/-- Two residues of `2m` lie over the same residue of `m` exactly when they differ by `0` or `m`. -/
theorem same_fibre (hn : n = 2 * m) (i j : ZMod n) :
    red hn i = red hn j ↔ i = j ∨ i = j + (m : ZMod n) := by
  rw [← sub_eq_zero, ← map_sub, red_eq_zero, sub_eq_zero, sub_eq_iff_eq_add, add_comm (m : ZMod n)]

theorem sum_fibre (hn : n = 2 * m) (F : ZMod m → ℝ) :
    ∑ i : ZMod n, F (red hn i) = 2 * ∑ k, F k := by
  rw [← Finset.sum_fiberwise univ (red hn) (fun i => F (red hn i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (univ.filter fun i : ZMod n => red hn i = k)
      = {((k.val : ℕ) : ZMod n), ((k.val : ℕ) : ZMod n) + (m : ZMod n)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← same_fibre hn, red_surj]
  rw [Finset.sum_congr rfl (g := fun _ => F k)
    (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, hc,
    Finset.card_pair (by simpa using (m_ne hn))]
  simp

theorem sum_up (hn : n = 2 * m) (q : ℝ) (g : ZMod m → ℝ) :
    ∑ i, up hn q g i = 2 * ∑ k, (if k = 0 then 0 else g k) - g 0 - q * g 0 := by
  have hmz := m_ne hn
  have key : ∀ i : ZMod n, up hn q g i = (fun k => if k = 0 then 0 else g k) (red hn i)
      + (if i = 0 then -g 0 else 0) + (if i = (m : ZMod n) then -(q * g 0) else 0) := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [up, hmz.symm]
    · by_cases h1 : i = m
      · have : red hn i = 0 := (red_eq_zero hn i).mpr (Or.inr h1)
        simp only [up, h1, hmz, ite_false, ite_true]
        rw [h1] at this; simp [this]
      · have : red hn i ≠ 0 := fun h => ((red_eq_zero hn i).mp h).elim h0 h1
        simp [up, h0, h1, this]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fibre hn (fun k => if k = 0 then 0 else g k), Finset.sum_ite_eq' univ (0 : ZMod n),
    Finset.sum_ite_eq' univ (m : ZMod n)]
  simp only [Finset.mem_univ, ite_true]; ring

/-- **The general bridge.** For `n = 2m`, `m` odd, and every marker `q`, the vectors killed at
`2m` residues are exactly the modes with eigenvalue `q` of the forbidden steps on `m` residues. -/
theorem general_bridge (hn : n = 2 * m) (hm : Odd m) (q : ℝ) (v : ZMod n → ℝ) :
    KernelN q v ↔ ∃ g : ZMod m → ℝ, ForbMode q g ∧ v = up hn q g := by
  have hmz := m_ne hn
  have dm := double_m (n := n) (m := m) hn
  constructor
  · intro h
    have e0 := h 0
    rw [step_sum] at e0; simp only [ite_true] at e0
    have hS : ∑ j, v j = v 0 := by linarith
    have ei : ∀ i, i ≠ 0 → v i = v 0 - (1 - q) * v (i + i) := by
      intro i hi
      have := h i
      rw [step_sum, hS] at this; simp only [hi, ite_false] at this
      linarith
    have em : v m = q * v 0 := by have := ei m hmz; rw [dm] at this; linarith
    let g : ZMod m → ℝ := fun k => if k = 0 then -v 0 else v ((k.val : ℕ) : ZMod n)
    have g0 : g 0 = -v 0 := by simp [g]
    have gi : ∀ i : ZMod n, i ≠ 0 → i ≠ m → g (red hn i) = v i := by
      intro i h0 h1
      have hr : red hn i ≠ 0 := fun h => ((red_eq_zero hn i).mp h).elim h0 h1
      simp only [g, hr, ite_false]
      set s : ZMod n := (((red hn i).val : ℕ) : ZMod n) with hs
      have hsr : red hn i = red hn s := (red_surj hn _).symm
      have s0 : s ≠ 0 := fun h => hr (by rw [hsr, h, map_zero])
      rcases (same_fibre hn i s).mp hsr with e | e
      · rw [e]
      · rw [ei i h0, ei s s0, e]
        congr 3
        linear_combination (-1 : ZMod n) * dm
    have hv : v = up hn q g := by
      funext i
      by_cases h0 : i = 0
      · subst h0; simp [up, g0]
      · by_cases h1 : i = m
        · simp only [up, h1, hmz, ite_false, ite_true, g0]; rw [em]; ring
        · simp only [up, h0, h1, ite_false]; exact (gi i h0 h1).symm
    refine ⟨g, ⟨?_, ?_⟩, hv⟩
    · have := sum_up hn q g
      rw [← hv, hS, g0] at this
      rw [g0]; linarith
    · intro k hk
      set s : ZMod n := ((k.val : ℕ) : ZMod n) with hs
      have hsr : red hn s = k := red_surj hn k
      have s0 : s ≠ 0 := fun h => hk (by rw [← hsr, h, map_zero])
      have s1 : s ≠ m := fun h => hk (by rw [← hsr, (red_eq_zero hn s).mpr (Or.inr h)])
      obtain ⟨d0, d1⟩ := double_ne hn hm s s0 s1
      have a := gi s s0 s1
      have b := gi (s + s) d0 d1
      rw [map_add, hsr] at b
      rw [hsr] at a
      rw [a, b, g0, ei s s0]; ring
  · rintro ⟨g, ⟨h0, hk⟩, rfl⟩ i
    rw [step_sum, sum_up hn, h0]
    by_cases hi : i = 0
    · subst hi; simp [up]
    · simp only [hi, ite_false]
      by_cases h1 : i = m
      · rw [h1, dm]; simp only [up, hmz, ite_false, ite_true]; ring
      · obtain ⟨d0, d1⟩ := double_ne hn hm i hi h1
        have hr : red hn i ≠ 0 := fun h => ((red_eq_zero hn i).mp h).elim hi h1
        have := hk _ hr
        simp only [up, hi, h1, d0, d1, ite_false, map_add]
        linarith

/-- The general bridge loses nothing: two modes with the same image are equal. -/
theorem up_injective (hn : n = 2 * m) (q : ℝ) (g g' : ZMod m → ℝ)
    (h : up hn q g = up hn q g') : g = g' := by
  funext k
  by_cases hk : k = 0
  · subst hk; have := congrFun h 0; simp only [up, ite_true] at this; linarith
  · set s : ZMod n := ((k.val : ℕ) : ZMod n) with hs
    have hsr : red hn s = k := red_surj hn k
    have s0 : s ≠ 0 := fun e => hk (by rw [← hsr, e, map_zero])
    have s1 : s ≠ m := fun e => hk (by rw [← hsr, (red_eq_zero hn s).mpr (Or.inr e)])
    have := congrFun h s
    simpa only [up, s0, s1, ite_false, hsr] using this

end General

/-! ## The pair five–six is unique

Let `g` be the positive root of `g² = (N-3) g + (N-1)`; for odd `N ≥ 5` this is the growth factor
of the unmarked walks on `N` residues. Used as a marker weight on `n` residues, `g` makes the step
matrix singular only for `N = 5` and `n = 6`. The statement is Dotti's; this proof does not use
the characteristic polynomial. -/

section Unique

/-- If `x i = s * x (2i)` for `i ≠ 0` and `s > 1`, every value is `0` or a power of `s` times
`x 0`. -/
theorem doubling_values {n : ℕ} [NeZero n] {s : ℝ} (hs : 1 < s) (x : ZMod n → ℝ)
    (hx : ∀ i, i ≠ 0 → x i = s * x (i + i)) (i : ZMod n) :
    x i = 0 ∨ ∃ h : ℕ, x i = s^h * x 0 := by
  classical
  by_contra hbad
  let B := univ.filter fun i : ZMod n => ¬ (x i = 0 ∨ ∃ h : ℕ, x i = s^h * x 0)
  have hB : B.Nonempty := ⟨i, by simpa [B] using hbad⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image B (fun i => |x i|) hB
  have hj' : ¬ (x j = 0 ∨ ∃ h : ℕ, x j = s^h * x 0) := (Finset.mem_filter.mp hj).2
  have j0 : j ≠ 0 := by
    rintro rfl; exact hj' (Or.inr ⟨0, by simp⟩)
  have e := hx j j0
  have hne : x (j + j) ≠ 0 := fun h => hj' (Or.inl (by rw [e, h, mul_zero]))
  have hlt : |x (j + j)| < |x j| := by
    rw [e, abs_mul, abs_of_pos (by linarith : (0:ℝ) < s)]
    have := abs_pos.mpr hne
    nlinarith
  have hgood : j + j ∉ B := fun h => absurd (hmin _ h) (not_le.mpr hlt)
  have hg : x (j + j) = 0 ∨ ∃ h : ℕ, x (j + j) = s^h * x 0 := by
    by_contra hc; exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  rcases hg with h | ⟨h, hh⟩
  · exact hne h
  · exact hj' (Or.inr ⟨h + 1, by rw [e, hh]; ring⟩)

/-- Powers of `s` from the second on are `A + B s` with natural coefficients. -/
theorem pow_form {c d : ℕ} {s : ℝ} (h : s^2 = c*s + d) (j : ℕ) :
    ∃ A B : ℕ, s^(j+2) = A + B*s ∧ (0 < c → 0 < B) := by
  induction j with
  | zero => exact ⟨d, c, by rw [zero_add, h]; ring, fun h => h⟩
  | succ j ih =>
    obtain ⟨A, B, e, hB⟩ := ih
    refine ⟨B*d, A + B*c, ?_, fun h => ?_⟩
    · push_cast
      calc s^(j+1+2) = s^(j+2) * s := by ring
        _ = (A + B*s)*s := by rw [e]
        _ = B*d + (A + B*c)*s := by linear_combination (B:ℝ) * h
    · have := Nat.mul_pos (hB h) h; omega

theorem half_unique {n : ℕ} [NeZero n] {i j : ZMod n} (hi : i ≠ 0) (hj : j ≠ 0)
    (h2i : i + i = 0) (h2j : j + j = 0) : i = j := by
  have key : ∀ a : ZMod n, a ≠ 0 → a + a = 0 → 2 * a.val = n := by
    intro a ha h
    have h1 : ((a.val + a.val : ℕ) : ZMod n) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : 0 < a.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
    have h3 := ZMod.val_lt a
    obtain ⟨t, ht⟩ := h1
    have : t = 1 := by
      have a1 : t < 2 := by
        by_contra hc; push Not at hc
        have := Nat.mul_le_mul_left n hc; omega
      interval_cases t <;> omega
    subst this; omega
  apply ZMod.val_injective
  have := key i hi h2i; have := key j hj h2j; omega

/-- **Uniqueness.** The positive root `g` of `g² = (N-3) g + (N-1)`, `N ≥ 5`, is a marker weight
at which the step matrix on `n ≥ 2` residues is singular, only for `N = 5` and `n = 6`. -/
theorem five_six_unique {n : ℕ} [NeZero n] (hn : 2 ≤ n) {N : ℕ} (hN : 5 ≤ N) {g : ℝ}
    (hg0 : 0 < g) (hg : g^2 = ((N:ℝ) - 3)*g + ((N:ℝ) - 1)) :
    (∃ v : ZMod n → ℝ, v ≠ 0 ∧ KernelN g v) ↔ N = 5 ∧ n = 6 := by
  constructor
  swap
  · rintro ⟨rfl, rfl⟩
    have h5 : √5^2 = 5 := Real.sq_sqrt (by norm_num)
    apply (kernel_nonzero_iff g).mpr
    right
    have : (g - 1 - √5) * (g - 1 + √5) = 0 := by push_cast at hg; linear_combination hg - h5
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rintro ⟨v, hv, hk⟩
  have hN5 : (5:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, rfl⟩ : ∃ c, N = c + 5 := ⟨N - 5, by omega⟩
  push_cast at hg hN5
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  set s := g - 1 with hsdef
  have hs2 : s^2 = (c:ℝ)*s + ((2*c+5 : ℕ):ℝ) := by push_cast; rw [hsdef]; linear_combination hg
  have hs1 : 1 < s := by
    by_contra hcon; push Not at hcon
    have h1 : -1 < s := by rw [hsdef]; linarith
    push_cast at hs2
    nlinarith [mul_nonneg hc0 (by linarith : (0:ℝ) ≤ 1 + s)]
  have hirr : Irrational s := by
    have ht : (2*s - c)^2 = (((c:ℤ)+4)^2 + 4 : ℤ) := by push_cast at hs2 ⊢; linear_combination 4*hs2
    have hI : Irrational (2*s - c) := by
      refine irrational_nrt_of_notint_nrt 2 _ ht ?_ (by norm_num)
      rintro ⟨y, hy⟩
      rw [hy] at ht
      have hz : y^2 = ((c:ℤ)+4)^2 + 4 := by exact_mod_cast ht
      have hc : (0:ℤ) ≤ c := Int.natCast_nonneg c
      have hz' : |y|^2 = ((c:ℤ)+4)^2 + 4 := by rw [sq_abs]; exact hz
      have hy0 := abs_nonneg y
      have a1 : (c:ℤ)+4 < |y| := by nlinarith
      have a2 : |y| < (c:ℤ)+5 := by nlinarith
      omega
    rintro ⟨r, hr⟩
    exact hI ⟨2*r - c, by push_cast; rw [hr]⟩
  -- the values `x i = (s-1) v i + v 0`
  have e0 := hk 0
  rw [step_sum] at e0; simp only [ite_true] at e0
  have hS : ∑ j, v j = v 0 := by linarith
  have ev : ∀ i, i ≠ 0 → v i = v 0 + s * v (i + i) := by
    intro i hi
    have := hk i
    rw [step_sum, hS] at this; simp only [hi, ite_false] at this
    rw [hsdef]; linarith
  let x : ZMod n → ℝ := fun i => (s - 1) * v i + v 0
  have x0 : x 0 = s * v 0 := by simp only [x]; ring
  have hx : ∀ i, i ≠ 0 → x i = s * x (i + i) := by
    intro i hi; simp only [x]; rw [ev i hi]; ring
  have val := doubling_values hs1 x hx
  have ha : v 0 ≠ 0 := by
    intro h0
    apply hv; funext i
    have : x i = 0 := by
      rcases val i with h | ⟨h, hh⟩
      · exact h
      · rw [hh, x0, h0]; ring
    simp only [x, h0, add_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  let y : ZMod n → ℝ := fun i => x i / v 0
  have y0 : y 0 = s := by simp only [y]; rw [x0]; field_simp
  have hy : ∀ i, i ≠ 0 → y i = s * y (i + i) := by
    intro i hi; simp only [y]; rw [hx i hi]; ring
  have vy : ∀ i, i ≠ 0 → y i = 0 ∨ ∃ h : ℕ, y i = s^(h+2) := by
    intro i hi
    have : ∀ j, y j = 0 ∨ ∃ h : ℕ, y j = s^(h+1) := by
      intro j
      rcases val j with h | ⟨h, hh⟩
      · left; simp only [y]; rw [h, zero_div]
      · right; refine ⟨h, ?_⟩; simp only [y]; rw [hh, x0, div_eq_iff ha]; ring
    rw [hy i hi]
    rcases this (i + i) with h | ⟨h, hh⟩
    · left; rw [h, mul_zero]
    · right; exact ⟨h, by rw [hh]; ring⟩
  have hsum : ∑ i ∈ univ.erase (0 : ZMod n), y i = (n:ℝ) - 1 := by
    have h1 : ∑ i, x i = (s - 1) * v 0 + n * v 0 := by
      simp only [x]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS]
      simp [ZMod.card]
    have h2 : ∑ i, y i = s - 1 + n := by
      simp only [y, div_eq_mul_inv]; rw [← Finset.sum_mul, h1, ← div_eq_mul_inv, div_eq_iff ha]; ring
    have h3 := Finset.add_sum_erase univ y (Finset.mem_univ (0 : ZMod n))
    rw [h2, y0] at h3; linarith
  -- natural coefficients
  have form : ∀ i, ∃ A B : ℕ, i ≠ 0 → (y i = A + B*s ∧ (y i ≠ 0 → 0 < c → 0 < B)) := by
    intro i
    by_cases hi : i = 0
    · exact ⟨0, 0, fun h => absurd hi h⟩
    rcases vy i hi with h | ⟨h, hh⟩
    · exact ⟨0, 0, fun _ => ⟨by rw [h]; simp, fun hne => absurd h hne⟩⟩
    · obtain ⟨A, B, e, hB⟩ := pow_form hs2 h
      exact ⟨A, B, fun _ => ⟨by rw [hh, e], fun _ => hB⟩⟩
  choose A B hAB using form
  have hB0 : ∀ i, i ≠ 0 → B i = 0 := by
    have h1 : ((∑ i ∈ univ.erase (0 : ZMod n), A i : ℕ) : ℝ)
        + ((∑ i ∈ univ.erase (0 : ZMod n), B i : ℕ) : ℝ) * s = (n:ℝ) - 1 := by
      rw [← hsum]; push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => ((hAB i (Finset.ne_of_mem_erase hi)).1).symm
    have h2 : (∑ i ∈ univ.erase (0 : ZMod n), B i) = 0 := by
      by_contra hne
      set a := ∑ i ∈ univ.erase (0 : ZMod n), A i
      set b := ∑ i ∈ univ.erase (0 : ZMod n), B i
      have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast hne
      apply hirr
      refine ⟨((n:ℚ) - 1 - a) / b, ?_⟩
      push_cast; rw [div_eq_iff hbR]; linarith
    intro i hi
    exact (Finset.sum_eq_zero_iff.mp h2) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  obtain ⟨j, hjm, hj⟩ : ∃ j ∈ univ.erase (0 : ZMod n), y j ≠ 0 := by
    by_contra hcon; push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hsum
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hj0 := Finset.ne_of_mem_erase hjm
  have hc : c = 0 := by
    by_contra hne
    have := (hAB j hj0).2 hj (Nat.pos_of_ne_zero hne)
    rw [hB0 j hj0] at this; omega
  subst hc
  have s5 : s^2 = 5 := by rw [hs2]; norm_num
  have ynat : ∀ i, i ≠ 0 → y i = A i := by
    intro i hi; have := (hAB i hi).1; rw [hB0 i hi] at this; simpa using this
  -- every nonzero value sits on a residue whose double is `0`
  have half : ∀ i, i ≠ 0 → y i ≠ 0 → i + i = 0 := by
    intro i hi hne
    by_contra h2
    have a1 := ynat i hi
    have a2 := ynat (i+i) h2
    have a3 := hy i hi
    have hA2 : (A (i+i) : ℝ) ≠ 0 := by
      intro h; rw [a2, h, mul_zero] at a3; exact hne a3
    apply hirr
    refine ⟨(A i : ℚ) / A (i+i), ?_⟩
    push_cast; rw [div_eq_iff hA2, ← a1, ← a2]; exact a3
  have yj : y j = 5 := by
    have := hy j hj0
    rw [half j hj0 hj, y0] at this
    rw [this]; linarith
  have only : ∑ i ∈ univ.erase (0 : ZMod n), y i = y j := by
    refine Finset.sum_eq_single_of_mem j hjm fun i hi hij => ?_
    by_contra hne
    have hi0 := Finset.ne_of_mem_erase hi
    exact hij (half_unique hi0 hj0 (half i hi0 hne) (half j hj0 hj))
  rw [only, yj] at hsum
  have : (n:ℝ) = 6 := by linarith
  exact ⟨rfl, by exact_mod_cast this⟩

end Unique


end GoldwalkSix

#print axioms GoldwalkSix.det_quot
#print axioms GoldwalkSix.lift_apply
#print axioms GoldwalkSix.singular_iff
#print axioms GoldwalkSix.six_golden
#print axioms GoldwalkSix.recurrence_six
#print axioms GoldwalkSix.recurrence_poly
#print axioms GoldwalkSix.order_drops_six
#print axioms GoldwalkSix.order_three_fails
#print axioms GoldwalkSix.coincidence
#print axioms GoldwalkSix.ten_not_golden
#print axioms GoldwalkSix.mirror_five
#print axioms GoldwalkSix.mirror_only_five
#print axioms GoldwalkSix.bridge
#print axioms GoldwalkSix.toFive_toSix
#print axioms GoldwalkSix.kernel_nonzero_iff
#print axioms GoldwalkSix.general_bridge
#print axioms GoldwalkSix.up_injective
#print axioms GoldwalkSix.five_six_unique
