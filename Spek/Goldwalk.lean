import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# The unmarked walk
Companion to "Where the golden ratio hides in the five-residue walk"
(Gábor Molnár, Opus (Anthropic) and Dotti (OpenAI), December 2026).
The model (GOLDWALK) is Chloe Jane Tully's.

Every numbered theorem of the note is verified here, from the definition of a step onwards:
* Theorem 1: `theorem_one`.
* Theorem 2: `perron_exists`, `closed_growth`, `theorem_two`, `golden_iff`.
* Theorem 3: `theorem_three`, `theorem_three_unique`, `mass_increasing`; `T` is the Hawking
  temperature, taken as the definition. `radius_area` covers the radius and area conditions.
* Theorem 4: `theorem_four_equation`, `theorem_four_degree`; its corollary: `golden_all`.

Not formalised: the remarks and tables, the second (uncharged) family of Section 5, and the
physical input, that is, the formulas for the temperature and the mass.

Checked with Lean 4.37.1 and Mathlib v4.37.1.
-/

open Finset Polynomial

set_option linter.unusedSimpArgs false

namespace Goldwalk

/-- A step from residue `i` to residue `j` is unmarked and allowed when its increment
`j - i` is nonzero and differs from the current residue `i`. -/
def Step {n : ℕ} (i j : ZMod n) : Prop := j - i ≠ 0 ∧ j - i ≠ i

instance {n : ℕ} (i j : ZMod n) : Decidable (Step i j) := by unfold Step; infer_instance

/-- The number of unmarked walks of length `L` from `i` to `t` on `n` residues. -/
def walks (n : ℕ) [NeZero n] : ℕ → ZMod n → ZMod n → ℕ
  | 0, i, t => if i = t then 1 else 0
  | L + 1, i, t => ∑ j, if Step i j then walks n L j t else 0

/-! ## Theorem 1 -/

/-- `(re L, im L)` are the real and imaginary parts of `(-1 + i)^L`. -/
def gauss : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | L + 1 => (-(gauss L).1 - (gauss L).2, (gauss L).1 - (gauss L).2)

theorem sum5 (f : ZMod 5 → ℕ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

theorem walks_five (L : ℕ) :
    4 * (walks 5 (L+1) 0 1 : ℤ) = 2 * 2^(L+1) * Nat.fib (L+1) ∧
    4 * (walks 5 (L+1) 1 1 : ℤ) = 2^(L+1) * Nat.fib (L+2) + 2 * (gauss (L+1)).1 ∧
    4 * (walks 5 (L+1) 2 1 : ℤ) = 2^(L+1) * Nat.fib (L+2) + 2 * (gauss (L+1)).2 ∧
    4 * (walks 5 (L+1) 3 1 : ℤ) = 2^(L+1) * Nat.fib (L+2) - 2 * (gauss (L+1)).2 ∧
    4 * (walks 5 (L+1) 4 1 : ℤ) = 2^(L+1) * Nat.fib (L+2) - 2 * (gauss (L+1)).1 := by
  induction L with
  | zero => decide
  | succ L ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    have r0 : walks 5 (L+1+1) 0 1 = walks 5 (L+1) 1 1 + walks 5 (L+1) 2 1 + walks 5 (L+1) 3 1
        + walks 5 (L+1) 4 1 := by
      rw [walks, sum5, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide)]; ring
    have r1 : walks 5 (L+1+1) 1 1 = walks 5 (L+1) 0 1 + walks 5 (L+1) 3 1 + walks 5 (L+1) 4 1 := by
      rw [walks, sum5, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide)]; ring
    have r2 : walks 5 (L+1+1) 2 1 = walks 5 (L+1) 0 1 + walks 5 (L+1) 1 1 + walks 5 (L+1) 3 1 := by
      rw [walks, sum5, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_right (by decide)]; ring
    have r3 : walks 5 (L+1+1) 3 1 = walks 5 (L+1) 0 1 + walks 5 (L+1) 2 1 + walks 5 (L+1) 4 1 := by
      rw [walks, sum5, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)]; ring
    have r4 : walks 5 (L+1+1) 4 1 = walks 5 (L+1) 0 1 + walks 5 (L+1) 1 1 + walks 5 (L+1) 2 1 := by
      rw [walks, sum5, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]; ring
    have f3 : (Nat.fib (L+1+2) : ℤ) = Nat.fib (L+1) + Nat.fib (L+2) := by
      rw [show L+1+2 = (L+1)+2 from rfl, Nat.fib_add_two]; push_cast; rfl
    have g1 : (gauss (L+1+1)).1 = -(gauss (L+1)).1 - (gauss (L+1)).2 := rfl
    have g2 : (gauss (L+1+1)).2 = (gauss (L+1)).1 - (gauss (L+1)).2 := rfl
    have e2 : L + 1 + 1 = L + 2 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [r0]; push_cast; rw [e2, pow_succ 2 (L+1)]; linarith
    · rw [r1, g1, f3]; push_cast; rw [pow_succ 2 (L+1)]; linarith
    · rw [r2, g2, f3]; push_cast; rw [pow_succ 2 (L+1)]; linarith
    · rw [r3, g2, f3]; push_cast; rw [pow_succ 2 (L+1)]; linarith
    · rw [r4, g1, f3]; push_cast; rw [pow_succ 2 (L+1)]; linarith

/-- **Theorem 1.** For `L ≥ 1` the number `U` of unmarked closed walks of length `L` on five
residues, starting and ending at `1`, satisfies `4 U = 2^L F(L+1) + 2 Re (-1+i)^L`. -/
theorem theorem_one (L : ℕ) (hL : 1 ≤ L) :
    4 * (walks 5 L 1 1 : ℤ) = 2^L * Nat.fib (L+1) + 2 * (gauss L).1 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  exact (walks_five m).2.1

/-! ## Theorem 4 (with Theorem 2 as the case `k = 0`) -/

section Spectral

variable {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ}

/-- `v` is a positive eigenvector of the matrix of unmarked steps, with eigenvalue `g`. -/
def IsPerron (n : ℕ) [NeZero n] (v : ZMod n → ℝ) (g : ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ ∀ i, (∑ j, if Step i j then v j else 0) = g * v i

/-- `g` really is the growth factor: the total number of unmarked walks of length `L` lies
between two positive constants times `g ^ L`. -/
theorem growth (h : IsPerron n v g) (i : ZMod n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ,
      c * g^L ≤ ∑ t, (walks n L i t : ℝ) ∧ ∑ t, (walks n L i t : ℝ) ≤ C * g^L := by
  have key : ∀ L : ℕ, ∀ i, ∑ t, (walks n L i t : ℝ) * v t = g^L * v i := by
    intro L
    induction L with
    | zero => intro i; simp [walks]
    | succ L ih =>
      intro i
      have : ∀ t, (walks n (L+1) i t : ℝ) * v t
          = ∑ j, if Step i j then (walks n L j t : ℝ) * v t else 0 := by
        intro t; rw [walks]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      simp_rw [this]
      rw [Finset.sum_comm]
      have : ∀ j, (∑ t, if Step i j then (walks n L j t : ℝ) * v t else 0)
          = g^L * (if Step i j then v j else 0) := by
        intro j; split_ifs with hs
        · exact ih j
        · simp
      simp_rw [this]
      rw [← Finset.mul_sum, h.2 i]; ring
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image univ v ⟨0, mem_univ _⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ v ⟨0, mem_univ _⟩
  have hap := h.1 a
  have hbp := h.1 b
  have hip := h.1 i
  refine ⟨v i / v b, v i / v a, by positivity, by positivity, fun L => ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hbp, mul_comm (v i), ← key L i, Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hb t ht) (Nat.cast_nonneg _)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hap, mul_comm (v i), ← key L i, Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (ha t ht) (Nat.cast_nonneg _)

theorem row_zero (h : IsPerron n v g) : (g + 1) * v 0 = ∑ j, v j := by
  have e := h.2 0
  have : ∀ j : ZMod n, v j = (if Step 0 j then v j else 0) + (if j = 0 then v j else 0) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [Step]
    · simp [Step, hj]
  have s : ∑ j, v j = (∑ j, if Step 0 j then v j else 0) + ∑ j, (if j = 0 then v j else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => this j
  rw [s, e]; simp; ring

theorem row_ne (h : IsPerron n v g) {i : ZMod n} (hi : i ≠ 0) :
    (g + 1) * v i + v (2 * i) = ∑ j, v j := by
  have e := h.2 i
  have hii : i + i ≠ i := by simpa using hi
  have : ∀ j : ZMod n, v j = (if Step i j then v j else 0) + (if j = i then v j else 0)
      + (if j = i + i then v j else 0) := by
    intro j
    by_cases h1 : j = i
    · subst h1; simp [Step, hi]
    · by_cases h2 : j = i + i
      · subst h2; simp [Step, hi]
      · have h3 : j - i ≠ 0 := sub_ne_zero.mpr h1
        have h4 : j - i ≠ i := fun h5 => h2 (sub_eq_iff_eq_add.mp h5)
        simp [Step, h1, h2, h3, h4]
  have s : ∑ j, v j = (∑ j, if Step i j then v j else 0) + (∑ j, if j = i then v j else 0)
      + ∑ j, (if j = i + i then v j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => this j
  rw [s, e]; simp [two_mul]; ring

/-- `n - 1 ≤ y < n` and `1 < y`, where `y = g + 1`. -/
theorem y_bounds (h : IsPerron n v g) (hn : 2 ≤ n) :
    1 < g + 1 ∧ (n:ℝ) - 1 ≤ g + 1 ∧ g + 1 < n := by
  set y := g + 1 with hy
  set S := ∑ j, v j with hS
  have h0 := h.1 0
  have r0 : y * v 0 = S := row_zero h
  have hcard : (univ : Finset (ZMod n)).card = n := by simp [ZMod.card]
  have : Fact (1 < n) := ⟨hn⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hSgt : v 0 < S := by
    have : v 0 + v 1 ≤ S := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := {0, 1}) (t := univ) (f := v)
        (Finset.subset_univ _) (fun i _ _ => (h.1 i).le)
      rwa [Finset.sum_pair h10.symm] at this
    linarith [h.1 1]
  have y1 : 1 < y := by
    by_contra hc
    have : y * v 0 ≤ 1 * v 0 := mul_le_mul_of_nonneg_right (not_lt.mp hc) h0.le
    linarith
  have ypos : 0 < y := by linarith
  have small : ∀ i, i ≠ 0 → v i < v 0 := by
    intro i hi
    have := row_ne h hi
    have h2 := h.1 (2 * i)
    have : y * v i < y * v 0 := by rw [r0]; linarith
    exact lt_of_mul_lt_mul_left this ypos.le
  have small' : ∀ i, v i ≤ v 0 := by
    intro i; by_cases hi : i = 0
    · rw [hi]
    · exact (small i hi).le
  refine ⟨y1, ?_, ?_⟩
  · have low : ∀ i ∈ univ.erase (0 : ZMod n), (y - 1) / y * v 0 ≤ v i := by
      intro i hi
      have hi' : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have := row_ne h hi'
      have h2 := small' (2 * i)
      rw [div_mul_eq_mul_div, div_le_iff₀ ypos]
      have : y * v i + v (2*i) = S := this
      nlinarith
    have hs := Finset.card_nsmul_le_sum _ _ _ low
    have hS2 : S = v 0 + ∑ i ∈ univ.erase (0 : ZMod n), v i :=
      (Finset.add_sum_erase univ v (mem_univ 0)).symm
    rw [Finset.card_erase_of_mem (mem_univ _), hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n)] at hs
    push_cast at hs
    have h3 : ((n:ℝ) - 1) * ((y - 1) / y * v 0) ≤ (y - 1) * v 0 := by linarith
    have h4 : ((n:ℝ) - 1) * ((y - 1) / y * v 0) = ((n:ℝ) - 1) / y * ((y - 1) * v 0) := by
      field_simp
    rw [h4] at h3
    have h5 : 0 < (y - 1) * v 0 := mul_pos (by linarith) h0
    have h6 : ((n:ℝ) - 1) / y ≤ 1 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.mp hc) h5
      linarith
    exact (div_le_one ypos).mp h6
  · have : S < n * v 0 := by
      have : ∑ j, v j < ∑ _j : ZMod n, v 0 :=
        Finset.sum_lt_sum (fun i _ => small' i) ⟨1, mem_univ _, small 1 h10⟩
      rwa [Finset.sum_const, hcard, nsmul_eq_mul] at this
    rw [← r0] at this
    exact lt_of_mul_lt_mul_right this h0.le

/-- For `n = 2^k * m` and `h ≤ k`, exactly `2^h` residues are sent to `0` by `h` doublings. -/
theorem card_kill {k m : ℕ} (hn : n = 2^k * m) {h : ℕ} (hh : h ≤ k) :
    (univ.filter fun i : ZMod n => (2:ZMod n)^h * i = 0).card = 2^h := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨d, hd⟩ : ∃ d, n = 2^h * d := ⟨2^(k-h) * m, by
    rw [hn, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hh]⟩
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hd; omega
    · exact h0
  have himg : (univ.filter fun i : ZMod n => (2:ZMod n)^h * i = 0)
      = (Finset.range (2^h)).image fun j => ((j * d : ℕ) : ZMod n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hi
      have h1 : ((2^h * i.val : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact hi
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 : 2^h * d ∣ 2^h * i.val := hd ▸ h1
      obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
      refine ⟨j, ?_, ?_⟩
      · have h3 : i.val < 2^h * d := hd ▸ ZMod.val_lt i
        rw [hj, mul_comm] at h3
        exact Nat.lt_of_mul_lt_mul_right h3
      · rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
    · rintro ⟨j, -, rfl⟩
      have : ((2^h * (j * d) : ℕ) : ZMod n) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j, by rw [hd]; ring⟩
      push_cast at this ⊢; exact this
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < 2^h := by simpa using ha
  have hb' : b < 2^h := by simpa using hb
  have hab' : ((a * d : ℕ) : ZMod n) = ((b * d : ℕ) : ZMod n) := hab
  rw [ZMod.natCast_eq_natCast_iff'] at hab'
  have la : a * d < n := by rw [hd]; exact Nat.mul_lt_mul_of_pos_right ha' hd0
  have lb : b * d < n := by rw [hd]; exact Nat.mul_lt_mul_of_pos_right hb' hd0
  rw [Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb] at hab'
  exact Nat.eq_of_mul_eq_mul_right hd0 hab'

/-- The scalar equation, in closed form. -/
theorem scalar_closed (h : IsPerron n v g) (hn2 : 2 ≤ n) {k m : ℕ} (hn : n = 2^k * m)
    (hm : Odd m) :
    ((g+1)^2 - ((n:ℝ) - 1) * (g+1)) * ((g+1) + 2) = (g+1) + 1 + (-2/(g+1))^k := by
  obtain ⟨y1, -, -⟩ := y_bounds h hn2
  have r0 := row_zero h
  have rn := fun (i : ZMod n) (hi : i ≠ 0) => row_ne h hi
  have h0 := h.1 0
  generalize g + 1 = y at *
  set S := ∑ j, v j with hS
  have yp : 0 < y := by linarith
  have y1p : y + 1 ≠ 0 := by linarith
  have Sp : 0 < S := by rw [← r0]; positivity
  let w : ZMod n → ℝ := fun i => v i - S / (y + 1)
  have w0 : w 0 = S / (y * (y + 1)) := by
    have : v 0 = S / y := by rw [← r0]; field_simp
    simp only [w, this]; field_simp; ring
  have wstep : ∀ i, y * w i = - w (2 * i) + if i = 0 then (y + 1) * w 0 else 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp; ring
    · have := rn i hi
      simp only [w, ite_eq_right hi]
      field_simp
      linear_combination (y + 1) * this
  let W : ℕ → ℝ := fun h => ∑ i, w (2^h * i)
  have Wstep : ∀ h ≤ k, y * W h = - W (h+1) + (y + 1) * w 0 * 2^h := by
    intro h hh
    have e : ∀ i : ZMod n, y * w (2^h * i) = - w (2^(h+1) * i)
        + if (2:ZMod n)^h * i = 0 then (y + 1) * w 0 else 0 := by
      intro i
      rw [wstep (2^h * i), pow_succ', mul_assoc]
    simp only [W]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_const, card_kill hn hh,
      nsmul_eq_mul]
    push_cast; ring
  have Wk : W (k+1) = W k := by
    have hc : Nat.Coprime (2 + m) n := by
      rw [hn]
      refine Nat.Coprime.mul_right (Nat.Coprime.pow_right k ?_) ?_
      · rw [Nat.coprime_two_right]; exact (even_two).add_odd hm
      · have : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hm
        simpa using this
    let u := ZMod.unitOfCoprime (2 + m) hc
    have hu : (u : ZMod n) = ((2 + m : ℕ) : ZMod n) := ZMod.coe_unitOfCoprime _ hc
    have hz : (2:ZMod n)^k * (m : ZMod n) = 0 := by
      have : ((2^k * m : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
      push_cast at this; exact this
    have := Equiv.sum_comp (Units.mulLeft u) (fun i => w (2^k * i))
    simp only [W]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Units.mulLeft_apply, hu]; push_cast
    linear_combination (-i) * hz
  have closed : ∀ j ≤ k, (y + 2) * W (k - j) = w 0 * 2^(k-j) * ((y + 1) + (-2/y)^j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := Wstep k le_rfl
      rw [Wk] at this
      have h3 : (y + 1) * W k = (y + 1) * (w 0 * 2^k) := by linear_combination this
      have h4 := mul_left_cancel₀ y1p h3
      simp only [Nat.sub_zero, pow_zero]; rw [h4]; ring
    | succ j ih =>
      intro hj
      have i1 := ih (by omega)
      have i2 := Wstep (k - (j+1)) (by omega)
      have e : k - (j+1) + 1 = k - j := by omega
      rw [e] at i2
      have e2 : (2:ℝ)^(k-j) = 2 * 2^(k-(j+1)) := by rw [← e, pow_succ]; ring
      rw [e2] at i1
      have yn : y ≠ 0 := yp.ne'
      apply mul_left_cancel₀ yn
      have e3 : y * (-2/y)^(j+1) = -2 * (-2/y)^j := by rw [pow_succ]; field_simp
      linear_combination (y+2) * i2 - i1 - w 0 * 2^(k-(j+1)) * e3
  have c := closed k le_rfl
  have hcard : (univ : Finset (ZMod n)).card = n := by simp [ZMod.card]
  have W0 : W 0 = S - n * (S / (y + 1)) := by
    simp only [W, w, pow_zero, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [Nat.sub_self, W0, w0] at c
  simp only [pow_zero, mul_one] at c
  have hSn := Sp.ne'
  have hyn := yp.ne'
  generalize (-2/y)^k = z at *
  field_simp at c
  linear_combination c

end Spectral

/-- The correction term of the paper. -/
noncomputable def C (k : ℕ) (y : ℝ) : ℝ := 1 + ∑ h ∈ Finset.range k, 2^h * (-1/y)^(h+1)

theorem C_closed (k : ℕ) {y : ℝ} (hy : 0 < y) : (y + 2) * C k y = y + 1 + (-2/y)^k := by
  induction k with
  | zero => simp [C]; ring
  | succ k ih =>
    have e : C (k+1) y = C k y + 2^k * (-1/y)^(k+1) := by
      simp only [C, Finset.sum_range_succ]; ring
    have e1 : (-2/y)^k = 2^k * (-1/y)^k := by rw [← mul_pow]; congr 1; ring
    have e2 : (-2/y)^(k+1) = 2^(k+1) * (-1/y)^(k+1) := by rw [← mul_pow]; congr 1; ring
    have e3 : y * (-1/y)^(k+1) = - (-1/y)^k := by rw [pow_succ]; field_simp
    rw [e, mul_add, ih, e1, e2]
    linear_combination 2^k * e3

/-- **Theorem 4, the equation.** `y^2 - (n-1) y = C_k(y)` for `n = 2^k m`, `m` odd. -/
theorem theorem_four_equation {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ}
    (h : IsPerron n v g) (hn2 : 2 ≤ n) {k m : ℕ} (hn : n = 2^k * m) (hm : Odd m) :
    (g+1)^2 - ((n:ℝ) - 1) * (g+1) = C k (g+1) := by
  have hy := (y_bounds h hn2).1
  have a := scalar_closed h hn2 hn hm
  have b := C_closed k (y := g+1) (by linarith)
  have : (g + 1) + 2 ≠ 0 := by linarith
  apply mul_right_cancel₀ this
  rw [a, ← b]; ring

/-- **Theorem 2.** For odd `n`, `y - 1/y = n - 1`. -/
theorem theorem_two {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ}
    (h : IsPerron n v g) (hn2 : 2 ≤ n) (ho : Odd n) :
    (g+1) - 1/(g+1) = (n:ℝ) - 1 := by
  have hy := (y_bounds h hn2).1
  have a := theorem_four_equation h hn2 (k := 0) (m := n) (by simp) ho
  simp only [C, Finset.range_zero, Finset.sum_empty, add_zero] at a
  have : g + 1 ≠ 0 := by linarith
  field_simp
  linear_combination a

/-- Five residues: `(g - 1)^2 = 5`, that is `g = 1 + √5 = 2φ`. -/
theorem five_residues {v : ZMod 5 → ℝ} {g : ℝ} (h : IsPerron 5 v g) : (g - 1)^2 = 5 := by
  have a := theorem_four_equation h (by norm_num) (k := 0) (m := 5) (by norm_num) (by decide)
  simp only [C, Finset.range_zero, Finset.sum_empty, add_zero] at a
  push_cast at a
  linear_combination a

/-- The hypothesis is not empty: for five residues a positive eigenvector exists, with
eigenvalue `1 + √5 = 2φ`. -/
theorem five_exists {s : ℝ} (hs : s^2 = 5) (hp : 0 < s) :
    IsPerron 5 (fun i => if i = 0 then s + 3 else s + 2) (1 + s) := by
  constructor
  · intro i; dsimp only; split_ifs <;> linarith
  · intro i
    have e : ∀ f : ZMod 5 → ℝ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five
    rw [e]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
    have n1 : (1 : ZMod 5) ≠ 0 := by decide
    have n2 : (2 : ZMod 5) ≠ 0 := by decide
    have n3 : (3 : ZMod 5) ≠ 0 := by decide
    have n4 : (4 : ZMod 5) ≠ 0 := by decide
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide)]
      simp only [n1, n2, n3, n4, ↓reduceIte]
      linear_combination -hs
    · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide)]
      simp only [n1, n2, n3, n4, ↓reduceIte]
      linear_combination -hs
    · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_right (by decide)]
      simp only [n1, n2, n3, n4, ↓reduceIte]
      linear_combination -hs
    · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)]
      simp only [n1, n2, n3, n4, ↓reduceIte]
      linear_combination -hs
    · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [n1, n2, n3, n4, ↓reduceIte]
      linear_combination -hs

/-! ### The degree -/

/-- `y^k C_k(y)` as an integer polynomial. -/
noncomputable def D : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 => X * D k + Polynomial.C ((-1)^(k+1) * 2^k)

theorem D_natDegree (k : ℕ) : (D k).natDegree ≤ k := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [D]
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans (Nat.zero_le _)))
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X]; omega

theorem D_eval (k : ℕ) (y : ℝ) : (y + 2) * aeval y (D k) = y^k * (y + 1) + (-2)^k := by
  induction k with
  | zero => simp [D]; ring
  | succ k ih =>
    rw [D, map_add, map_mul, aeval_X, aeval_C]
    have e : (-2:ℝ)^k = (-1)^k * 2^k := by rw [← mul_pow]; norm_num
    have e' : (-2:ℝ)^(k+1) = (-1)^(k+1) * 2^(k+1) := by rw [← mul_pow]; norm_num
    rw [e] at ih; rw [e']
    simp only [algebraMap_int_eq, eq_intCast]; push_cast
    linear_combination y * ih

theorem D_coeff_zero (k : ℕ) : (D (k+1)).coeff 0 = (-1)^(k+1) * 2^k := by
  rw [D, coeff_add, mul_coeff_zero, coeff_X_zero, zero_mul, zero_add, coeff_C_zero]

/-- The monic integer polynomial that vanishes at `y`. -/
noncomputable def P (n k : ℕ) : ℤ[X] := X^k * (X * (X - Polynomial.C ((n:ℤ) - 1))) - D k

theorem P_monic (n k : ℕ) : (P n k).Monic := by
  have m1 : (X^k * (X * (X - Polynomial.C ((n:ℤ) - 1))) : ℤ[X]).Monic :=
    (monic_X_pow k).mul (monic_X.mul (monic_X_sub_C _))
  have d1 : (X^k * (X * (X - Polynomial.C ((n:ℤ) - 1))) : ℤ[X]).natDegree = k + 2 := by
    rw [(monic_X_pow k).natDegree_mul (monic_X.mul (monic_X_sub_C _)),
      monic_X.natDegree_mul (monic_X_sub_C _), natDegree_X_pow, natDegree_X, natDegree_X_sub_C]
  refine m1.sub_of_left ?_
  rw [degree_eq_natDegree m1.ne_zero, d1]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  have := D_natDegree k
  exact_mod_cast (by omega : (D k).natDegree < k + 2)

theorem degree_ge_three_y {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ}
    (h : IsPerron n v g) (hn4 : 4 ≤ n) (he : Even n) :
    3 ≤ (minpoly ℚ (g+1)).natDegree := by
  obtain ⟨k', m, hm, hnk⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := by
    rcases k' with _ | k
    · exfalso
      rw [pow_zero, one_mul] at hnk
      rw [← hnk] at hm
      exact (Nat.not_even_iff_odd.mpr hm) he
    · exact ⟨k, rfl⟩
  obtain ⟨-, yl, yu⟩ := y_bounds h (by omega)
  have eqn := theorem_four_equation h (by omega) hnk hm
  have hn4' : (4:ℝ) ≤ n := by exact_mod_cast hn4
  generalize g + 1 = y at *
  have y3 : 3 ≤ y := by linarith
  have yp : 0 < y := by linarith
  have cc := C_closed (k+1) yp
  have hz : |(-2/y)^(k+1)| < 1 := by
    rw [abs_pow]
    have : |(-2/y)| < 1 := by
      rw [abs_div, abs_of_pos yp, abs_neg, abs_two, div_lt_one yp]; linarith
    exact pow_lt_one₀ (abs_nonneg _) this (by omega)
  obtain ⟨z1, z2⟩ := abs_lt.mp hz
  have C0 : 0 < C (k+1) y := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ y + 2) (not_lt.mp hc)
    linarith
  have C1 : C (k+1) y < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.mp hc) (by linarith : 0 ≤ y + 2)
    linarith
  have ylt : (n:ℝ) - 1 < y := by
    by_contra hc
    have : y * (y - ((n:ℝ) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos yp.le (by linarith)
    nlinarith
  have root : aeval y (P n (k+1)) = 0 := by
    have hD := D_eval (k+1) y
    have e : (-2/y)^(k+1) * y^(k+1) = (-2)^(k+1) := by
      rw [← mul_pow]; congr 1; field_simp
    have : y + 2 ≠ 0 := by linarith
    apply mul_left_cancel₀ this
    rw [P, map_sub, map_mul, map_mul, map_sub, map_pow, aeval_X, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]; push_cast
    linear_combination (y+2) * y^(k+1) * eqn + y^(k+1) * cc - hD + e
  have hint : IsIntegral ℤ y := ⟨P n (k+1), P_monic n (k+1), by rwa [aeval_def] at root⟩
  have hdeg : (minpoly ℚ y).natDegree = (minpoly ℤ y).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
    exact (minpoly.monic hint).natDegree_map _
  rw [hdeg]
  by_contra hlt
  have hlt : (minpoly ℤ y).natDegree < 3 := not_le.mp hlt
  have fm := minpoly.monic hint
  have fr := minpoly.aeval ℤ y
  have fd : minpoly ℤ y ∣ P n (k+1) := minpoly.isIntegrallyClosed_dvd hint root
  generalize minpoly ℤ y = f at *
  rw [aeval_eq_sum_range' hlt, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at fr
  simp only [zsmul_eq_mul, pow_zero, pow_one, mul_one] at fr
  have lead : f.coeff f.natDegree = 1 := fm
  interval_cases hd : f.natDegree
  · -- degree 0
    have c1 : f.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have c2 : f.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [lead, c1, c2] at fr; norm_num at fr
  · -- degree 1: an integer strictly between n - 1 and n
    have c2 : f.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [lead, c2] at fr
    have hy : y = ((- f.coeff 0 : ℤ) : ℝ) := by push_cast at fr ⊢; linarith
    rw [hy] at ylt yu
    have a1 : (n:ℤ) - 1 < - f.coeff 0 := by exact_mod_cast ylt
    have a2 : - f.coeff 0 < (n:ℤ) := by exact_mod_cast yu
    omega
  · -- degree 2: the trace argument
    rw [lead] at fr
    obtain ⟨u, hu⟩ := fd
    have hc : (P n (k+1)).coeff 0 = f.coeff 0 * u.coeff 0 := by rw [hu, mul_coeff_zero]
    have hc' : (P n (k+1)).coeff 0 = -((-1)^(k+1) * 2^k) := by
      rw [P, coeff_sub, D_coeff_zero, mul_coeff_zero, coeff_X_pow]; simp
    have dv : f.coeff 0 ∣ 2^k := by
      have h1 : f.coeff 0 ∣ -((-1)^(k+1) * 2^k) := ⟨u.coeff 0, by rw [← hc', hc]⟩
      rw [dvd_neg] at h1
      rcases neg_one_pow_eq_or ℤ (k+1) with h2 | h2
      · rwa [h2, one_mul] at h1
      · rwa [h2, neg_one_mul, dvd_neg] at h1
    have q1 : |f.coeff 0| ≤ 2^k := Int.le_of_dvd (by positivity) ((abs_dvd _ _).mpr dv)
    have q2 : 2 * 2^k ≤ n := by
      have hm1 : 1 ≤ m := hm.pos
      calc 2 * 2^k = 2^(k+1) * 1 := by ring
        _ ≤ 2^(k+1) * m := Nat.mul_le_mul_left _ hm1
        _ = n := hnk.symm
    have q1' : |(f.coeff 0 : ℝ)| ≤ 2^k := by exact_mod_cast q1
    have q2' : 2 * (2:ℝ)^k ≤ n := by exact_mod_cast q2
    obtain ⟨b1, b2⟩ := abs_le.mp q1'
    set q := f.coeff 0
    set p := f.coeff 1
    have eA : ((-p : ℤ) : ℝ) * y = y^2 + q := by push_cast at fr ⊢; linear_combination -fr
    have lo : (n:ℝ) - 2 < ((-p : ℤ) : ℝ) := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) yp.le
      nlinarith
    have hi : ((-p : ℤ) : ℝ) < n := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) yp.le
      nlinarith
    have t1 : (n:ℤ) - 2 < -p := by exact_mod_cast lo
    have t2 : -p < (n:ℤ) := by exact_mod_cast hi
    have t3 : -p = (n:ℤ) - 1 := by omega
    rw [t3] at eA
    push_cast at eA
    have r1 : (-1:ℝ) < q := by linarith
    have r2 : (q:ℝ) < 0 := by linarith
    have r1' : -1 < q := by exact_mod_cast r1
    have r2' : q < 0 := by exact_mod_cast r2
    omega

/-- **Theorem 4, the degree.** For even `n ≥ 4` the growth factor has degree at least `3`. -/
theorem theorem_four_degree {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ}
    (h : IsPerron n v g) (hn4 : 4 ≤ n) (he : Even n) : 3 ≤ (minpoly ℚ g).natDegree := by
  have a := degree_ge_three_y h hn4 he
  have e : minpoly ℚ (g + 1) = (minpoly ℚ g).comp (X - Polynomial.C 1) := by
    have := minpoly.add_algebraMap (A := ℚ) g 1
    simpa using this
  rw [e, natDegree_comp, natDegree_X_sub_C, mul_one] at a
  exact a

/-- **Corollary.** For even `n ≥ 4` the growth factor is not in `ℚ(√5)`. -/
theorem even_never_golden {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ}
    (h : IsPerron n v g) (hn4 : 4 ≤ n) (he : Even n) (s : ℝ) (hs : s^2 = 5) (p q : ℚ) :
    g ≠ p + q * s := by
  intro hg
  have a := theorem_four_degree h hn4 he
  let Q : ℚ[X] := (X - Polynomial.C p)^2 - Polynomial.C (5 * q^2)
  have m1 : ((X - Polynomial.C p)^2 : ℚ[X]).Monic := (monic_X_sub_C p).pow 2
  have d1 : ((X - Polynomial.C p)^2 : ℚ[X]).natDegree = 2 := by
    rw [(monic_X_sub_C p).natDegree_pow, natDegree_X_sub_C]
  have Qm : Q.Monic := by
    refine m1.sub_of_left ?_
    rw [degree_eq_natDegree m1.ne_zero, d1]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  have Qr : aeval g Q = 0 := by
    simp only [Q, map_sub, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, eq_ratCast]
    rw [hg]; linear_combination (q:ℝ)^2 * hs
  have Qd : Q.natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [d1, natDegree_C]; norm_num
  have := natDegree_le_natDegree (minpoly.min ℚ g Qm Qr)
  omega

/-! ## Section 5: the algebra of the black-hole statements -/

/-- The stationarity equation of the Hawking temperature is the rule `y - 1/y = t + 3/t`,
with `y = r^2/(ab)` and `t = a/b`. -/
theorem theorem_three_algebra {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    r^4 - (a^2 + 3*b^2) * r^2 - a^2*b^2 = 0 ↔
      r^2/(a*b) - 1/(r^2/(a*b)) = a/b + 3/(a/b) := by
  have hr' := hr.ne'; have ha' := ha.ne'; have hb' := hb.ne'
  constructor
  · intro e
    field_simp
    linear_combination e
  · intro e
    field_simp at e
    linear_combination e

/-- Tully's two conditions: the radius condition gives `a^2 + Q^2 = M^2/φ`, the area condition
then fixes `a^2 = M^2/φ`, and this leaves `Q = 0`. -/
theorem radius_area {φ M a Q rp rm : ℝ} (hφ : φ^2 = φ + 1) (hφ0 : 0 < φ)
    (sum : rp + rm = 2*M) (prod : rp * rm = a^2 + Q^2) (radius : rp = φ * M)
    (area : rp^2 + a^2 = 2 * φ * M^2) :
    a^2 + Q^2 = M^2/φ ∧ a^2 = M^2/φ ∧ Q = 0 := by
  have h1 : a^2 + Q^2 = M^2/φ := by
    rw [eq_div_iff hφ0.ne', ← prod, show rm = 2*M - rp by linarith, radius]
    linear_combination (M^2 * (1 - φ)) * hφ
  have h2 : a^2 = M^2/φ := by
    rw [eq_div_iff hφ0.ne', show a^2 = 2*φ*M^2 - rp^2 by linarith, radius]
    linear_combination (M^2 * (1 - φ)) * hφ
  refine ⟨h1, h2, ?_⟩
  have : Q^2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

end Goldwalk

namespace Goldwalk

/-! ## A. The positive eigenvector exists -/

/-- `E a i = 1` if `a` doublings send `i` to `0`, and `0` otherwise. -/
noncomputable def E {n : ℕ} (a : ℕ) (i : ZMod n) : ℝ := if (2:ZMod n)^a * i = 0 then 1 else 0

/-- The deviation of the eigenvector from a constant. -/
noncomputable def w {n : ℕ} (y : ℝ) : ℕ → ZMod n → ℝ
  | 0, i => E 0 i
  | k + 1, i => w y k i + (E (k+1) i - E k i) * (-1/y)^(k+1)

theorem E_double {n : ℕ} (a : ℕ) (i : ZMod n) : E a (2 * i) = E (a+1) i := by
  simp only [E]; rw [show (2:ZMod n)^a * (2 * i) = 2^(a+1) * i by ring]

theorem E_mono {n : ℕ} {a : ℕ} {i : ZMod n} (h : E a i = 1) : E (a+1) i = 1 := by
  simp only [E] at *
  split_ifs at h with h1
  · rw [ite_eq_left]; rw [pow_succ', mul_assoc, h1, mul_zero]
  · norm_num at h

theorem E_cases {n : ℕ} (a : ℕ) (i : ZMod n) : E a i = 0 ∨ E a i = 1 := by
  simp only [E]; split_ifs <;> simp

theorem w_step {n : ℕ} {y : ℝ} (hy : y ≠ 0) (k : ℕ) (i : ZMod n) :
    y * w y k i + w y k (2 * i) = (y + 1) * E 0 i + (E (k+1) i - E k i) * (-1/y)^k := by
  induction k with
  | zero => simp only [w, E_double]; ring
  | succ k ih =>
    simp only [w, E_double]
    have e : y * (-1/y)^(k+1) = - (-1/y)^k := by rw [pow_succ]; field_simp
    linear_combination ih + (E (k+1) i - E k i) * e

theorem w_bound {n : ℕ} {y : ℝ} (hy : 1 < y) (k : ℕ) (i : ZMod n) :
    (E k i = 0 → w y k i = 0) ∧ |w y k i| ≤ 1 := by
  have hz : |(-1/y)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith : (0:ℝ) < y)]
    exact (div_le_one (by linarith)).mpr hy.le
  induction k with
  | zero =>
    refine ⟨fun h => h, ?_⟩
    simp only [w]; rcases E_cases 0 i with h | h <;> rw [h] <;> simp
  | succ k ih =>
    rcases E_cases k i with h | h
    · have h0 := ih.1 h
      simp only [w, h0, h, sub_zero, zero_add]
      refine ⟨fun h1 => by rw [h1, zero_mul], ?_⟩
      rcases E_cases (k+1) i with h1 | h1
      · rw [h1]; simp
      · rw [h1, one_mul, abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
    · have h1 := E_mono h
      simp only [w, h, h1, sub_self, zero_mul, add_zero]
      exact ⟨fun h2 => by norm_num at h2, ih.2⟩

theorem sum_E {n : ℕ} [NeZero n] {k m : ℕ} (hn : n = 2^k * m) {a : ℕ} (ha : a ≤ k) :
    ∑ i : ZMod n, E a i = 2^a := by
  simp only [E]
  rw [← Finset.sum_filter, Finset.sum_const, card_kill hn ha, nsmul_eq_mul]; push_cast; ring

theorem sum_w {n : ℕ} [NeZero n] {k m : ℕ} (hn : n = 2^k * m) (y : ℝ) {a : ℕ} (ha : a ≤ k) :
    ∑ i : ZMod n, w y a i = C a y := by
  induction a with
  | zero => simp only [w]; rw [sum_E hn ha]; simp [C]
  | succ a ih =>
    simp only [w]
    rw [Finset.sum_add_distrib, ih (by omega), ← Finset.sum_mul, Finset.sum_sub_distrib,
      sum_E hn ha, sum_E hn (by omega)]
    simp only [C, Finset.sum_range_succ]; ring

theorem split_zero {n : ℕ} [NeZero n] (v : ZMod n → ℝ) :
    ∑ j, v j = (∑ j, if Step 0 j then v j else 0) + v 0 := by
  have : ∀ j : ZMod n, v j = (if Step 0 j then v j else 0) + (if j = 0 then v j else 0) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [Step]
    · simp [Step, hj]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]; simp

theorem split_ne {n : ℕ} [NeZero n] (v : ZMod n → ℝ) {i : ZMod n} (hi : i ≠ 0) :
    ∑ j, v j = (∑ j, if Step i j then v j else 0) + v i + v (2 * i) := by
  have : ∀ j : ZMod n, v j = (if Step i j then v j else 0) + (if j = i then v j else 0)
      + (if j = i + i then v j else 0) := by
    intro j
    by_cases h1 : j = i
    · subst h1; simp [Step, hi]
    · by_cases h2 : j = i + i
      · subst h2; simp [Step, hi]
      · have h3 : j - i ≠ 0 := sub_ne_zero.mpr h1
        have h4 : j - i ≠ i := fun h5 => h2 (sub_eq_iff_eq_add.mp h5)
        simp [Step, h1, h2, h3, h4]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [two_mul]

theorem E_stable {n k m : ℕ} [NeZero n] (hn : n = 2^k * m) (hm : Odd m) (i : ZMod n) :
    E (k+1) i = E k i := by
  have hc : Nat.Coprime (2 + m) n := by
    rw [hn]
    refine Nat.Coprime.mul_right (Nat.Coprime.pow_right k ?_) ?_
    · rw [Nat.coprime_two_right]; exact (even_two).add_odd hm
    · have : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hm
      simpa using this
  have hu : IsUnit ((2 + m : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hz : (2:ZMod n)^k * (m : ZMod n) = 0 := by
    have : ((2^k * m : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
    push_cast at this; exact this
  have key : (2:ZMod n)^(k+1) * i = ((2 + m : ℕ) : ZMod n) * (2^k * i) := by
    push_cast; linear_combination (-i) * hz
  have : (2:ZMod n)^(k+1) * i = 0 ↔ (2:ZMod n)^k * i = 0 := by rw [key]; exact hu.mul_right_eq_zero
  simp only [E, this]

theorem C_mem (k : ℕ) {y : ℝ} (hy : 3 ≤ y) : 0 < C k y ∧ C k y ≤ 1 := by
  have yp : 0 < y := by linarith
  have cc := C_closed k yp
  have hz : |(-2/y)^k| ≤ 1 := by
    rw [abs_pow]
    refine pow_le_one₀ (abs_nonneg _) ?_
    rw [abs_div, abs_of_pos yp, abs_neg, abs_two, div_le_one yp]; linarith
  obtain ⟨z1, z2⟩ := abs_le.mp hz
  constructor
  · by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ y + 2) (not_lt.mp hc)
    linarith
  · by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.mp hc) (by linarith : 0 < y + 2)
    linarith

/-- From a root of the scalar equation to a positive eigenvector. -/
theorem perron_of_root {n : ℕ} [NeZero n] {k m : ℕ} (hn : n = 2^k * m) (hm : Odd m) {y : ℝ}
    (hy : 1 < y) (h : y^2 - ((n:ℝ) - 1) * y = C k y) :
    IsPerron n (fun i => y + w y k i) (y - 1) := by
  have hcard : (univ : Finset (ZMod n)).card = n := by simp [ZMod.card]
  have S : ∑ j : ZMod n, (y + w y k j) = y * (y + 1) := by
    rw [Finset.sum_add_distrib, sum_w hn y le_rfl, Finset.sum_const, hcard, nsmul_eq_mul]
    linear_combination -h
  have st : ∀ i : ZMod n, y * w y k i + w y k (2 * i) = (y + 1) * E 0 i := by
    intro i; rw [w_step (by linarith) k i, E_stable hn hm i]; ring
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.mp (w_bound hy k i).2).1
    dsimp only; linarith
  · by_cases hi : i = 0
    · subst hi
      have a := split_zero (fun i : ZMod n => y + w y k i)
      have b := st 0
      rw [mul_zero] at b
      have e0 : E 0 (0 : ZMod n) = 1 := by simp [E]
      rw [e0] at b
      have b' : w y k (0 : ZMod n) = 1 := by
        apply mul_left_cancel₀ (by linarith : y + 1 ≠ 0); linear_combination b
      rw [S] at a
      dsimp only at a ⊢
      rw [b'] at a ⊢
      linear_combination -a
    · have a := split_ne (fun i : ZMod n => y + w y k i) hi
      have b := st i
      have e0 : E 0 i = 0 := by simp [E, hi]
      rw [e0] at b
      rw [S] at a
      dsimp only at a ⊢
      linear_combination -a - b

/-- **Existence.** For every `n ≥ 4` there is a positive eigenvector. -/
theorem perron_exists (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) : ∃ v g, IsPerron n v g := by
  obtain ⟨k, m, hm, hnk⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn4
  let f : ℝ → ℝ := fun y => y^2 - ((n:ℝ) - 1) * y - C k y
  have fc : ContinuousOn f (Set.Icc ((n:ℝ) - 1) n) := by
    have h0 : ∀ y ∈ Set.Icc ((n:ℝ) - 1) n, y ≠ 0 := fun y hy => by have := hy.1; linarith
    have hC : ContinuousOn (fun y => C k y) (Set.Icc ((n:ℝ) - 1) n) := by
      have hs : ContinuousOn (fun y : ℝ => ∑ h ∈ Finset.range k, (2:ℝ)^h * (-1/y)^(h+1))
          (Set.Icc ((n:ℝ) - 1) n) := by
        refine continuousOn_finsetSum _ fun h _ => ?_
        have hq : ContinuousOn (fun y : ℝ => -1/y) (Set.Icc ((n:ℝ) - 1) n) :=
          continuousOn_const.div continuousOn_id h0
        have hp : ContinuousOn (fun y : ℝ => (-1/y)^(h+1)) (Set.Icc ((n:ℝ) - 1) n) :=
          hq.pow (h+1)
        exact continuousOn_const.mul hp
      exact continuousOn_const.add hs
    exact (((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id))).sub hC
  have ha := C_mem k (y := (n:ℝ) - 1) (by linarith)
  have hb := C_mem k (y := (n:ℝ)) (by linarith)
  have f1 : f ((n:ℝ) - 1) ≤ 0 := by simp only [f]; nlinarith [ha.1]
  have f2 : 0 ≤ f n := by simp only [f]; nlinarith [hb.2]
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc (by linarith) fc ⟨f1, f2⟩
  refine ⟨_, _, perron_of_root hnk hm (y := y) (by have := hy.1; linarith) ?_⟩
  simp only [f] at hfy; linarith

/-! ## B. Closed walks with a fixed start -/

theorem walks_add {n : ℕ} [NeZero n] (a b : ℕ) (i t : ZMod n) :
    walks n (a + b) i t = ∑ j, walks n a i j * walks n b j t := by
  induction a generalizing i with
  | zero => simp [walks]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring, walks]
    simp only [walks, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ih j
    · simp

theorem two_steps {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (t : ZMod n) :
    ∃ j : ZMod n, Step t j ∧ Step j 1 := by
  rcases Nat.lt_or_ge 4 n with h5 | h4
  · by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ : ∃ x : ZMod n, ∀ j : ZMod n, 2 * j = 1 → j = x := by
      by_cases hex : ∃ x : ZMod n, 2 * x = 1
      · obtain ⟨x, hx⟩ := hex
        exact ⟨x, fun j hj => by linear_combination (-j) * hx + x * hj⟩
      · push Not at hex
        exact ⟨0, fun j hj => absurd hj (hex j)⟩
    have sub : (univ : Finset (ZMod n)) ⊆ {t, t + t, 1, x} := by
      intro j _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hj
      push Not at hj
      obtain ⟨j1, j2, j3, j4⟩ := hj
      refine hcon j ⟨sub_ne_zero.mpr j1, fun h => j2 (sub_eq_iff_eq_add.mp h)⟩
        ⟨sub_ne_zero.mpr j3.symm, fun h => j4 (hx j ?_)⟩
      linear_combination -h
    have c1 := Finset.card_le_card sub
    have c2 : ({t, t + t, 1, x} : Finset (ZMod n)).card ≤ 4 := Finset.card_le_four
    have hcard : (univ : Finset (ZMod n)).card = n := by simp [ZMod.card]
    omega
  · obtain rfl : n = 4 := by omega
    revert t; decide

theorem walks_two_pos {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (t : ZMod n) : 1 ≤ walks n 2 t 1 := by
  obtain ⟨j, h1, h2⟩ := two_steps hn4 t
  have one : ∀ j : ZMod n, Step j 1 → 1 ≤ walks n 1 j 1 := by
    intro j hj
    have := Finset.single_le_sum (f := fun k => if Step j k then walks n 0 k 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (1 : ZMod n))
    rw [walks]; simpa [hj, walks] using this
  have := Finset.single_le_sum (f := fun k => if Step t k then walks n 1 k 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h3 := one j h2
  rw [walks]
  simp only [ite_eq_left h1] at this
  exact h3.trans this

/-- **`g` is the growth factor of the closed walks from `1` to `1`.** -/
theorem closed_growth {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ} (h : IsPerron n v g)
    (hn4 : 4 ≤ n) : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ L, 2 ≤ L →
      c * g^L ≤ (walks n L 1 1 : ℝ) ∧ (walks n L 1 1 : ℝ) ≤ K * g^L := by
  obtain ⟨c, K, hc, hK, hb⟩ := growth h 1
  have gp : 0 < g := by have := (y_bounds h (by omega)).1; linarith
  refine ⟨c / g^2, K, by positivity, hK, fun L hL => ⟨?_, ?_⟩⟩
  · obtain ⟨M, rfl⟩ : ∃ M, L = M + 2 := ⟨L - 2, by omega⟩
    have e : c / g^2 * g^(M+2) = c * g^M := by rw [pow_add]; field_simp
    rw [e, walks_add]
    refine (hb M).1.trans ?_
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    have : (1:ℝ) ≤ walks n 2 j 1 := by exact_mod_cast walks_two_pos hn4 j
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) this
  · refine le_trans ?_ (hb L).2
    exact Finset.single_le_sum (f := fun t => (walks n L 1 t : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ (1 : ZMod n))

/-! ## C. The Lucas numbers -/

theorem fib_descent (F : ℕ) : ∀ G : ℕ, G^2 = F^2 + F * G + 1 →
    ∃ j, F = Nat.fib (2*j) ∧ G = Nat.fib (2*j+1) := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro G h
    rcases Nat.eq_zero_or_pos F with h0 | hF
    · subst h0
      refine ⟨0, by simp, ?_⟩
      have : G^2 = 1 := by simpa using h
      simpa using this
    · have l1 : F < G := by nlinarith
      have l2 : G ≤ 2 * F := by by_contra hc; push Not at hc; nlinarith
      obtain ⟨a, ha⟩ : ∃ a, G = F + a := ⟨G - F, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, F = a + b := ⟨F - a, by omega⟩
      have ap : 0 < a := by omega
      subst ha; subst hb
      obtain ⟨j, j1, j2⟩ := ih b (by omega) a (by nlinarith)
      refine ⟨j + 1, ?_, ?_⟩
      · rw [show 2 * (j+1) = 2*j + 2 by ring, Nat.fib_add_two, ← j1, ← j2]; ring
      · rw [show 2 * (j+1) + 1 = (2*j+1) + 2 by ring, Nat.fib_add_two,
          show 2*j+1+1 = 2*j+2 by ring, Nat.fib_add_two, ← j1, ← j2]; ring

/-- The Lucas number of odd index `2j+1`. -/
def lucasOdd (j : ℕ) : ℕ := Nat.fib (2*j) + Nat.fib (2*j+2)

theorem pell {m s : ℕ} (h : m^2 + 4 = 5 * s^2) : ∃ j, m = lucasOdd j ∧ s = Nat.fib (2*j+1) := by
  have l : s ≤ m := by
    by_contra hc; push Not at hc
    rcases Nat.eq_zero_or_pos s with h0 | hs
    · subst h0; omega
    · nlinarith
  have par : m % 2 = s % 2 := by
    have h1 : Even (m^2 + 4) ↔ Even (5 * s^2) := by rw [h]
    have h2 : ¬ Even 5 := by decide
    have h3 : Even 4 := by decide
    simp only [Nat.even_add, Nat.even_mul, Nat.even_pow, h2, h3, iff_true, false_or, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_true] at h1
    rw [Nat.even_iff, Nat.even_iff] at h1; omega
  obtain ⟨F, hF⟩ : ∃ F, m = 2 * F + s := ⟨(m - s) / 2, by omega⟩
  subst hF
  obtain ⟨j, j1, j2⟩ := fib_descent F s (by nlinarith)
  exact ⟨j, by rw [lucasOdd, Nat.fib_add_two, ← j1, ← j2]; ring, j2⟩

theorem pell_conv (j : ℕ) : (lucasOdd j)^2 + 4 = 5 * (Nat.fib (2*j+1))^2 := by
  have key : (Nat.fib (2*j+1))^2 = (Nat.fib (2*j))^2 + Nat.fib (2*j) * Nat.fib (2*j+1) + 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j+1) = 2*j + 2 by ring, show 2*j+2+1 = (2*j+1) + 2 by ring,
        Nat.fib_add_two (n := 2*j+1), show 2*j+1+1 = 2*j+2 by ring, Nat.fib_add_two (n := 2*j)]
      nlinarith
  rw [lucasOdd, Nat.fib_add_two]; nlinarith

theorem rat_int_of_sq {r : ℚ} {N : ℤ} (h : r^2 = N) : ∃ z : ℤ, r = z := by
  have hi : IsIntegral ℤ r := by
    refine ⟨Polynomial.X^2 - Polynomial.C N, Polynomial.monic_X_pow_sub_C N (by norm_num), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h]; simp
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨z, by rw [← hz]; simp⟩

theorem sqrt_five_irr {s : ℝ} (hs : s^2 = 5) {a b : ℚ} (h : (a:ℝ) + b * s = 0) : b = 0 := by
  by_contra hb
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have e : s = ((-a / b : ℚ) : ℝ) := by push_cast; field_simp; linarith
  rw [e] at hs
  have hs' : (-a / b)^2 = ((5:ℤ):ℚ) := by push_cast; exact_mod_cast hs
  obtain ⟨z, hz⟩ := rat_int_of_sq hs'
  rw [hz] at hs'
  have h5 : z^2 = 5 := by exact_mod_cast hs'
  have h1 : z < 3 := by nlinarith
  have h2 : -3 < z := by nlinarith
  interval_cases z <;> omega

/-- **Theorem 2, the golden cases.** For odd `n ≥ 5` the growth factor lies in `ℚ(√5)` exactly
when `n - 1` is a Lucas number of odd index. -/
theorem golden_iff {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ} (h : IsPerron n v g)
    (hn : 5 ≤ n) (ho : Odd n) {s : ℝ} (hs : s^2 = 5) :
    (∃ p q : ℚ, g = p + q * s) ↔ ∃ j, n = lucasOdd j + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have eqn := theorem_four_equation h (by omega) (k := 0) (m := m + 1) (by simp) ho
  simp only [C, Finset.range_zero, Finset.sum_empty, add_zero] at eqn
  push_cast at eqn
  have eqn' : (g+1)^2 - m * (g+1) = 1 := by linear_combination eqn
  constructor
  · rintro ⟨p, q, hg⟩
    have e1 : (((p+1)^2 + 5*q^2 - m*(p+1) - 1 : ℚ) : ℝ) + ((2*(p+1)*q - m*q : ℚ) : ℝ) * s = 0 := by
      rw [hg] at eqn'; push_cast; linear_combination eqn' - (q:ℝ)^2 * hs
    have e2 := sqrt_five_irr hs e1
    have e3 : (p+1)^2 + 5*q^2 - m*(p+1) - 1 = 0 := by
      rw [e2, Rat.cast_zero, zero_mul, add_zero] at e1; exact Rat.cast_eq_zero.mp e1
    have hq : q ≠ 0 := by
      intro hq
      rw [hq] at e3
      have e4 : (2*(p+1) - m)^2 = ((m^2 + 4 : ℤ) : ℚ) := by push_cast; linear_combination 4 * e3
      obtain ⟨z, hz⟩ := rat_int_of_sq e4
      rw [hz] at e4
      have e5 : z^2 = (m:ℤ)^2 + 4 := by exact_mod_cast e4
      have e6 : |z|^2 = (m:ℤ)^2 + 4 := by rw [sq_abs]; exact e5
      have hz0 := abs_nonneg z
      have a1 : (m:ℤ) < |z| := by nlinarith
      have hm4 : (4:ℤ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
      nlinarith
    have e4 : 2*(p+1) = m := by
      apply mul_right_cancel₀ hq; linear_combination e2
    have e5 : (10*q)^2 = ((5*(m^2+4) : ℤ) : ℚ) := by
      push_cast; linear_combination 20 * e3 + (-10*(p+1) + 5*m) * e4 
    obtain ⟨z, hz⟩ := rat_int_of_sq e5
    rw [hz] at e5
    have e6 : z^2 = 5 * ((m:ℤ)^2 + 4) := by exact_mod_cast e5
    have h5 : (5:ℤ) ∣ z := by
      have d1 : (5:ℤ) ∣ z^2 := ⟨_, e6⟩
      have d2 : (z % 5)^2 % 5 = 0 := by
        have := Int.emod_emod_of_dvd (z^2) (dvd_refl (5:ℤ))
        rw [← Int.emod_eq_zero_of_dvd d1, pow_two, pow_two, ← Int.mul_emod]
      have d3 := Int.emod_nonneg z (by norm_num : (5:ℤ) ≠ 0)
      have d4 := Int.emod_lt_of_pos z (by norm_num : (0:ℤ) < 5)
      refine Int.dvd_of_emod_eq_zero ?_
      generalize z % 5 = u at d2 d3 d4 ⊢
      interval_cases u <;> simp_all
    obtain ⟨t, rfl⟩ := h5
    have e7 : (m:ℤ)^2 + 4 = 5 * t^2 := by linarith
    have e8 : m^2 + 4 = 5 * t.natAbs^2 := by
      zify; rw [sq_abs]; exact e7
    obtain ⟨j, hj, -⟩ := pell e8
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨j, hj⟩
    have hm : m = lucasOdd j := by omega
    have pc := pell_conv j
    rw [← hm] at pc
    set t := Nat.fib (2*j+1)
    have pc' : (m:ℝ)^2 + 4 = 5 * (t:ℝ)^2 := by exact_mod_cast pc
    have fac : (2*(g+1) - m - t*s) * (2*(g+1) - m + t*s) = 0 := by
      linear_combination 4 * eqn' + pc' - (t:ℝ)^2 * hs
    rcases mul_eq_zero.mp fac with h1 | h1
    · exact ⟨m/2 - 1, t/2, by push_cast; linarith⟩
    · exact ⟨m/2 - 1, -t/2, by push_cast; linarith⟩

/-- **Corollary.** For every `n ≥ 4` the growth factor lies in `ℚ(√5)` exactly when `n` is odd and
`n - 1` is a Lucas number of odd index. -/
theorem golden_all {n : ℕ} [NeZero n] {v : ZMod n → ℝ} {g : ℝ} (h : IsPerron n v g)
    (hn : 4 ≤ n) {s : ℝ} (hs : s^2 = 5) :
    (∃ p q : ℚ, g = p + q * s) ↔ Odd n ∧ ∃ j, n = lucasOdd j + 1 := by
  rcases Nat.even_or_odd n with he | ho
  · constructor
    · rintro ⟨p, q, hg⟩
      exact absurd hg (even_never_golden h hn he s hs p q)
    · rintro ⟨ho, -⟩
      exact absurd he (Nat.not_even_iff_odd.mpr ho)
  · have h5 : 5 ≤ n := by obtain ⟨k, hk⟩ := ho; omega
    rw [golden_iff h h5 ho hs]
    exact ⟨fun h => ⟨ho, h⟩, fun h => h.2⟩

/-! ## D. The Hawking temperature -/

/-- The Hawking temperature at fixed `a` and `Q`, with `b^2 = a^2 + Q^2`; `c` stands for
`1/(4π)`. -/
noncomputable def T (c a b r : ℝ) : ℝ := c * ((r^2 - b^2) / (r * (r^2 + a^2)))

theorem T_deriv {c a b r : ℝ} (hr : 0 < r) (ha : 0 < a) :
    HasDerivAt (T c a b)
      (c * (-(r^4 - (a^2 + 3*b^2) * r^2 - a^2*b^2) / (r * (r^2 + a^2))^2)) r := by
  have h2 : HasDerivAt (fun x : ℝ => x^2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have num : HasDerivAt (fun x : ℝ => x^2 - b^2) (2 * r) r := h2.sub_const _
  have den : HasDerivAt (fun x : ℝ => x * (x^2 + a^2)) (1 * (r^2 + a^2) + r * (2 * r)) r :=
    (hasDerivAt_id r).mul (h2.add_const _)
  have hd : r * (r^2 + a^2) ≠ 0 := by positivity
  have := (num.div den hd).const_mul c
  convert this using 1
  congr 2; ring

/-- **Theorem 3.** The temperature is stationary exactly where `y - 1/y = t + 3/t`. -/
theorem theorem_three {c a b r : ℝ} (hc : 0 < c) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    deriv (T c a b) r = 0 ↔ r^2/(a*b) - 1/(r^2/(a*b)) = a/b + 3/(a/b) := by
  rw [← theorem_three_algebra hr ha hb, (T_deriv hr ha).deriv]
  have hd : (r * (r^2 + a^2))^2 ≠ 0 := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hc.ne'
    · rcases div_eq_zero_iff.mp h with h | h
      · linarith
      · exact absurd h hd
  · intro h; rw [h]; simp

/-- There is exactly one such radius, and it lies outside extremality (`r > b`, i.e. `r₊ > r₋`). -/
theorem theorem_three_unique {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    ∃ r, (0 < r ∧ deriv (T c a b) r = 0) ∧ b < r ∧
      ∀ r', 0 < r' → deriv (T c a b) r' = 0 → r' = r := by
  have conv : ∀ r, 0 < r → (deriv (T c a b) r = 0 ↔ r^4 - (a^2 + 3*b^2) * r^2 - a^2*b^2 = 0) :=
    fun r hr => (theorem_three hc hr ha hb).trans (theorem_three_algebra hr ha hb).symm
  let f : ℝ → ℝ := fun r => r^4 - (a^2 + 3*b^2) * r^2 - a^2*b^2
  have fc : Continuous f := by simp only [f]; fun_prop
  have hab := mul_pos ha hb
  have f1 : f b < 0 := by simp only [f]; nlinarith [pow_pos hb 4, pow_pos hab 2]
  have f2 : 0 < f (2*(a+b)) := by
    have e : f (2*(a+b)) = (2*(a+b))^2 * (3*a^2 + 8*(a*b) + b^2) - a^2*b^2 := by simp only [f]; ring
    rw [e]
    have g1 : 4*b^2 ≤ (2*(a+b))^2 := by nlinarith [sq_nonneg a]
    have g2 : 3*a^2 ≤ 3*a^2 + 8*(a*b) + b^2 := by nlinarith [sq_nonneg b]
    have := mul_le_mul g1 g2 (by positivity) (by positivity)
    nlinarith [pow_pos hab 2]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by linarith : b ≤ 2*(a+b)) fc.continuousOn
    ⟨f1.le, f2.le⟩
  have hbr : b < r := lt_of_le_of_ne hr.1 (fun h => by rw [← h] at hfr; linarith)
  have rp : 0 < r := hb.trans hbr
  refine ⟨r, ⟨rp, (conv r rp).mpr hfr⟩, hbr, fun r' hr' h' => ?_⟩
  have h2 := (conv r' hr').mp h'
  have h1 : r^4 - (a^2 + 3*b^2) * r^2 - a^2*b^2 = 0 := hfr
  have fac : (r'^2 - r^2) * (r'^2 + r^2 - (a^2 + 3*b^2)) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.mp fac with h | h
  · have : (r' - r) * (r' + r) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3 <;> linarith
  · exfalso
    have : r^2 * r'^2 + a^2*b^2 = 0 := by linear_combination r^2 * h - h1
    have := mul_pos (pow_pos rp 2) (pow_pos hr' 2)
    nlinarith [pow_pos hab 2]

/-- At fixed `a` and `Q` the mass `M = (r^2 + b^2)/(2r)` increases with `r` for `r > b`. -/
theorem mass_increasing {b r r' : ℝ} (hb : 0 < b) (h1 : b < r) (h2 : r < r') :
    (r^2 + b^2)/(2*r) < (r'^2 + b^2)/(2*r') := by
  have rp : 0 < r := hb.trans h1
  have rp' : 0 < r' := rp.trans h2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (r' - r) * (r * r' - b^2) := by
    refine mul_pos (by linarith) ?_
    nlinarith
  nlinarith

end Goldwalk

#print axioms Goldwalk.theorem_one
#print axioms Goldwalk.growth
#print axioms Goldwalk.theorem_two
#print axioms Goldwalk.five_residues
#print axioms Goldwalk.five_exists
#print axioms Goldwalk.theorem_four_equation
#print axioms Goldwalk.theorem_four_degree
#print axioms Goldwalk.even_never_golden
#print axioms Goldwalk.theorem_three_algebra
#print axioms Goldwalk.radius_area
#print axioms Goldwalk.perron_exists
#print axioms Goldwalk.closed_growth
#print axioms Goldwalk.golden_iff
#print axioms Goldwalk.theorem_three
#print axioms Goldwalk.theorem_three_unique
#print axioms Goldwalk.mass_increasing
#print axioms Goldwalk.golden_all
