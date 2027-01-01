/-
  MiertElso.lean
  Miért a φ az első? Egy ok a lépésre és a pontra, minden emlékezethosszra.

  Az axióma és a kérés Molnár Gáboré (2026-12-26): „ez az első lehetséges művelet”, „nincs más, amivel
  dolgozhasson a természet”. A kiváltó észrevétel (a legsűrűbb óra) Grokboté. Bizonyítás: Opus (Claude, Anthropic).

  Tétel: ha egy szabály egész, megfordítható, és minden iránya valódi (minden gyöke valós), akkor, ha van benne
  növekedés, a legnagyobb aránya legalább φ. A „kéttagú” kikötés nem kell.
  Hogy a természet az elsőt választja, az axióma, nem tétel.
-/
import Spek.FuzioMegfordit

namespace MiertElso

open Real Polynomial

/-! ### 1. A szabály -/

/-- A P valós alakja. -/
noncomputable abbrev val (P : ℤ[X]) : ℝ[X] := P.map (Int.castRingHom ℝ)

/-- Egész, megfordítható szabály, amelynek minden iránya valódi. A foka az emlékezet hossza. -/
structure Szabaly (P : ℤ[X]) : Prop where
  monic : P.Monic
  egyseg : IsUnit (P.coeff 0)
  valodi : (val P).Splits

/-- r a szabály egyik aránya. -/
def Gyok (P : ℤ[X]) (r : ℝ) : Prop := (val P).eval r = 0

lemma val_monic {P : ℤ[X]} (h : P.Monic) : (val P).Monic := h.map _

lemma mem_iff {P : ℤ[X]} (h : P.Monic) {r : ℝ} : r ∈ (val P).roots ↔ Gyok P r := by
  rw [mem_roots (val_monic h).ne_zero]; rfl

/-! ### 2. Az egyenlőtlenség, amely mindent visz -/

noncomputable def F (u : ℝ) : ℝ := log u + (goldenRatio - 1) * log (u - 1) + (goldenRatio + 1) * log (u - 2)

lemma key {u : ℝ} (h0 : 0 < u) (hu : u ≤ goldenRatio ^ 2) (h1 : u ≠ 1) (h2 : u ≠ 2) :
    F u ≤ 0 ∧ (F u = 0 → u = goldenRatio ^ 2 ∨ u = 2 - goldenRatio) := by
  have g := goldenRatio_sq
  have g1 := one_lt_goldenRatio
  have g2 := goldenRatio_lt_two
  have L : 0 < log goldenRatio := log_pos g1
  have gp := goldenRatio_pos
  have l2 : log (goldenRatio ^ 2) = 2 * log goldenRatio := by rw [log_pow]; norm_num
  have li : log (goldenRatio - 1) = -log goldenRatio := by
    rw [← log_inv]; congr 1
    exact (inv_eq_of_mul_eq_one_right (by nlinarith)).symm
  unfold F
  rcases lt_or_gt_of_ne h1 with a | a
  · -- 0 < u < 1
    have e1 : log (u - 1) = log ((1 - u) * goldenRatio) - log goldenRatio := by
      rw [log_mul (by linarith) gp.ne', ← log_neg_eq_log (u - 1), neg_sub]; ring
    have e2 : log (u - 2) = log ((2 - u) * (goldenRatio - 1)) + log goldenRatio := by
      rw [log_mul (by linarith) (by linarith), li, ← log_neg_eq_log (u - 2), neg_sub]; ring
    have e0 : log u = log (u * goldenRatio ^ 2) - 2 * log goldenRatio := by
      rw [log_mul h0.ne' (by positivity), l2]; ring
    have b1 := log_le_sub_one_of_pos (mul_pos (by linarith : 0 < 1 - u) gp)
    have b2 := log_le_sub_one_of_pos (mul_pos (by linarith : 0 < 2 - u) (by linarith : 0 < goldenRatio - 1))
    have b0 := log_le_sub_one_of_pos (mul_pos h0 (by positivity : 0 < goldenRatio ^ 2))
    have m1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ goldenRatio - 1)
    have m2 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ goldenRatio + 1)
    have z : (u * goldenRatio ^ 2 - 1) + (goldenRatio - 1) * ((1 - u) * goldenRatio - 1) +
        (goldenRatio + 1) * ((2 - u) * (goldenRatio - 1) - 1) = 0 := by
      linear_combination (3 - u) * g
    rw [e0, e1, e2]
    refine ⟨by nlinarith, fun h => Or.inr ?_⟩
    by_contra hne
    have : u * goldenRatio ^ 2 ≠ 1 := by
      intro h'
      apply hne
      have : (u - (2 - goldenRatio)) * goldenRatio ^ 2 = 0 := by
        linear_combination h' + (goldenRatio - 1) * g
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h (by positivity)
    have s0 := log_lt_sub_one_of_pos (mul_pos h0 (by positivity : 0 < goldenRatio ^ 2)) this
    nlinarith
  · rcases lt_or_gt_of_ne h2 with b | b
    · -- 1 < u < 2
      have e2 : log (u - 2) = log (2 - u) := by rw [← log_neg_eq_log (u - 2), neg_sub]
      have b0 := log_le_sub_one_of_pos h0
      have b1 := log_le_sub_one_of_pos (by linarith : 0 < u - 1)
      have b2 := log_le_sub_one_of_pos (by linarith : 0 < 2 - u)
      have m1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ goldenRatio - 1)
      have m2 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ goldenRatio + 1)
      rw [e2]
      have : log u + (goldenRatio - 1) * log (u - 1) + (goldenRatio + 1) * log (2 - u) < 0 := by nlinarith
      exact ⟨this.le, fun h => absurd h this.ne⟩
    · -- 2 < u ≤ φ²
      rcases hu.eq_or_lt with c | c
      · refine ⟨le_of_eq ?_, fun _ => Or.inl c⟩
        rw [c, l2, g, show goldenRatio + 1 - 1 = goldenRatio by ring,
          show goldenRatio + 1 - 2 = goldenRatio - 1 by ring, li]; ring
      · have a0 := log_lt_log h0 c
        have a1 : log (u - 1) < log goldenRatio := log_lt_log (by linarith) (by linarith)
        have a2 : log (u - 2) < log (goldenRatio - 1) := log_lt_log (by linarith) (by linarith)
        rw [l2] at a0
        rw [li] at a2
        have m1 := mul_lt_mul_of_pos_left a1 (by linarith : 0 < goldenRatio - 1)
        have m2 := mul_lt_mul_of_pos_left a2 (by linarith : 0 < goldenRatio + 1)
        have : log u + (goldenRatio - 1) * log (u - 1) + (goldenRatio + 1) * log (u - 2) < 0 := by nlinarith
        exact ⟨this.le, fun h => absurd h this.ne⟩

/-! ### 3. A szorzatok egészek -/

lemma abs_prod_map (s : Multiset ℝ) (f : ℝ → ℝ) : |(s.map f).prod| = (s.map fun r => |f r|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [abs_mul, ih]

lemma prod_sq_sub {P : ℤ[X]} (hP : Szabaly P) (t : ℝ) :
    ((val P).roots.map fun r => r ^ 2 - t ^ 2).prod = (val P).eval t * (val P).eval (-t) := by
  rw [hP.valodi.eval_eq_prod_roots_of_monic (val_monic hP.monic),
    hP.valodi.eval_eq_prod_roots_of_monic (val_monic hP.monic), ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  ring

lemma sqrt_two_pow (n : ℕ) : ∃ c d : ℤ, √2 ^ n = c + d * √2 ∧ (-√2) ^ n = c - d * √2 := by
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, d, h1, h2⟩ := ih
    refine ⟨2 * d, c, ?_, ?_⟩
    · rw [pow_succ, h1]; push_cast; linear_combination (d : ℝ) * s
    · rw [pow_succ, h2]; push_cast; linear_combination (d : ℝ) * s

lemma eval_sqrt_two (Q : ℤ[X]) : ∃ c d : ℤ, (val Q).eval √2 = c + d * √2 ∧ (val Q).eval (-√2) = c - d * √2 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, d, h1, h2⟩ := hp
    obtain ⟨c', d', h1', h2'⟩ := hq
    refine ⟨c + c', d + d', ?_, ?_⟩
    · rw [val, Polynomial.map_add, eval_add, h1, h1']; push_cast; ring
    · rw [val, Polynomial.map_add, eval_add, h2, h2']; push_cast; ring
  | monomial n a =>
    obtain ⟨c, d, h1, h2⟩ := sqrt_two_pow n
    refine ⟨a * c, a * d, ?_, ?_⟩
    · rw [val, map_monomial, eval_monomial, h1]; push_cast; simp; ring
    · rw [val, map_monomial, eval_monomial, h2]; push_cast; simp; ring

/-- A √2-nél vett szorzat páratlan egész, tehát legalább 1. -/
lemma two_big {P : ℤ[X]} (hP : Szabaly P) : 1 ≤ |(val P).eval √2 * (val P).eval (-√2)| := by
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  obtain ⟨c, d, h1, h2⟩ := eval_sqrt_two P.divX
  have e : val P = val P.divX * X + C ((P.coeff 0 : ℤ) : ℝ) := by
    conv_lhs => rw [val, ← divX_mul_X_add P]
    simp [val]
  set a := P.coeff 0 with ha
  have p1 : (val P).eval √2 = ((a + 2 * d : ℤ) : ℝ) + c * √2 := by
    rw [e]; simp only [eval_add, eval_mul, eval_X, eval_C, h1]; push_cast; linear_combination (d : ℝ) * s
  have p2 : (val P).eval (-√2) = ((a + 2 * d : ℤ) : ℝ) - c * √2 := by
    rw [e]; simp only [eval_add, eval_mul, eval_X, eval_C, h2]; push_cast; linear_combination (d : ℝ) * s
  have q : (val P).eval √2 * (val P).eval (-√2) = (((a + 2 * d) ^ 2 - 2 * c ^ 2 : ℤ) : ℝ) := by
    rw [p1, p2]; push_cast; linear_combination (-(c : ℝ) ^ 2) * s
  rw [q]
  have : (a + 2 * d) ^ 2 - 2 * c ^ 2 ≠ 0 := by
    intro h
    have hu := hP.egyseg
    rw [← ha] at hu
    rcases Int.isUnit_iff.mp hu with h' | h' <;> rw [h'] at h <;> ring_nf at h <;> omega
  exact_mod_cast Int.one_le_abs this

/-! ### 4. A főtétel -/

lemma sum_le_zero {s : Multiset ℝ} {f : ℝ → ℝ} (h : ∀ x ∈ s, f x ≤ 0) : (s.map f).sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have := h a (Multiset.mem_cons_self a s)
    have := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    linarith

lemma all_zero {s : Multiset ℝ} {f : ℝ → ℝ} (h : ∀ x ∈ s, f x ≤ 0) (hs : 0 ≤ (s.map f).sum) : ∀ x ∈ s, f x = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at hs
    have ha := h a (Multiset.mem_cons_self a s)
    have hr : (s.map f).sum ≤ 0 := sum_le_zero fun x hx => h x (Multiset.mem_cons_of_mem hx)
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · linarith
    · exact ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by linarith) x hx

lemma log_prod_map (s : Multiset ℝ) (f : ℝ → ℝ) (h : ∀ x ∈ s, f x ≠ 0) :
    log (s.map f).prod = (s.map fun r => log (f r)).sum := by
  rw [log_multiset_prod (fun y hy => by obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact h x hx),
    Multiset.map_map]; rfl

lemma eval_int (P : ℤ[X]) (t : ℤ) : (val P).eval (t : ℝ) = ((P.eval t : ℤ) : ℝ) := by
  rw [val, eval_map, eval₂_at_intCast]; simp

/-- Ha minden arány legfeljebb φ (és ±1 nincs köztük), akkor mind φ vagy 1/φ nagyságú. -/
theorem tight {P : ℤ[X]} (hP : Szabaly P) (h1 : P.eval 1 ≠ 0) (h1' : P.eval (-1) ≠ 0)
    (hall : ∀ r ∈ (val P).roots, |r| ≤ goldenRatio) :
    (∀ r ∈ (val P).roots, r ^ 2 = goldenRatio ^ 2 ∨ r ^ 2 = 2 - goldenRatio) ∧
      ((val P).roots.map fun r => log (r ^ 2)).sum = 0 := by
  have hm := hP.monic
  have n0 : (val P).eval 0 = ((P.coeff 0 : ℤ) : ℝ) := by
    rw [← coeff_zero_eq_eval_zero, val, coeff_map]; rfl
  have u0 : |((P.coeff 0 : ℤ) : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.mp hP.egyseg
  have r0 : ∀ r ∈ (val P).roots, r ^ 2 ≠ 0 := by
    intro r hr h
    have h : r = 0 := by simpa using h
    have := (mem_iff hm).mp hr
    unfold Gyok at this
    rw [h, n0] at this; rw [this] at u0; simp at u0
  have e1 : (val P).eval 1 = ((P.eval 1 : ℤ) : ℝ) := by simpa using eval_int P 1
  have e1' : (val P).eval (-1) = ((P.eval (-1) : ℤ) : ℝ) := by simpa using eval_int P (-1)
  have r1 : ∀ r ∈ (val P).roots, r ^ 2 - 1 ≠ 0 := by
    intro r hr h
    have hg := (mem_iff hm).mp hr
    unfold Gyok at hg
    rcases mul_eq_zero.mp (show (r - 1) * (r + 1) = 0 by linear_combination h) with h | h
    · rw [show r = 1 by linarith, e1] at hg; exact h1 (by exact_mod_cast hg)
    · rw [show r = -1 by linarith, e1'] at hg; exact h1' (by exact_mod_cast hg)
  have big := two_big hP
  have p2 := prod_sq_sub hP √2
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at p2
  have r2 : ∀ r ∈ (val P).roots, r ^ 2 - 2 ≠ 0 := by
    intro r hr h
    have : ((val P).roots.map fun r => r ^ 2 - 2).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, h⟩)
    rw [← p2, this] at big; norm_num at big
  have s0 : ((val P).roots.map fun r => log (r ^ 2)).sum = 0 := by
    rw [← log_prod_map _ _ r0]
    have := prod_sq_sub hP 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, neg_zero, n0] at this
    rw [this, ← log_abs, abs_mul, u0]; simp
  have s1 : 0 ≤ ((val P).roots.map fun r => log (r ^ 2 - 1)).sum := by
    rw [← log_prod_map _ _ r1]
    have := prod_sq_sub hP 1
    rw [one_pow, e1, e1'] at this
    rw [this, ← log_abs]
    apply log_nonneg
    exact_mod_cast Int.one_le_abs (mul_ne_zero h1 h1')
  have s2 : 0 ≤ ((val P).roots.map fun r => log (r ^ 2 - 2)).sum := by
    rw [← log_prod_map _ _ r2, p2, ← log_abs]
    exact log_nonneg big
  have g1 := one_lt_goldenRatio
  have total : 0 ≤ ((val P).roots.map fun r => F (r ^ 2)).sum := by
    unfold F
    rw [Multiset.sum_map_add, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, s0]
    have := mul_nonneg (by linarith : 0 ≤ goldenRatio - 1) s1
    have := mul_nonneg (by linarith : 0 ≤ goldenRatio + 1) s2
    linarith
  have k : ∀ r ∈ (val P).roots, F (r ^ 2) ≤ 0 ∧ (F (r ^ 2) = 0 → r ^ 2 = goldenRatio ^ 2 ∨ r ^ 2 = 2 - goldenRatio) := by
    intro r hr
    refine key (lt_of_le_of_ne (sq_nonneg r) (r0 r hr).symm) ?_ (sub_ne_zero.mp (r1 r hr)) (sub_ne_zero.mp (r2 r hr))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) (hall r hr) 2
  exact ⟨fun r hr => (k r hr).2 (all_zero (fun x hx => (k x hx).1) total r hr), s0⟩

lemma core {P : ℤ[X]} (hP : Szabaly P) (h1 : P.eval 1 ≠ 0) (h1' : P.eval (-1) ≠ 0) {ρ : ℝ} (hρ : Gyok P ρ) :
    ∃ r, Gyok P r ∧ goldenRatio ≤ |r| := by
  by_contra hc
  push Not at hc
  obtain ⟨t, s0⟩ := tight hP h1 h1' fun r hr => (hc r ((mem_iff hP.monic).mp hr)).le
  have g1 := one_lt_goldenRatio
  have g2 := goldenRatio_lt_two
  have e : ∀ r ∈ (val P).roots, r ^ 2 = 2 - goldenRatio := by
    intro r hr
    rcases t r hr with h | h
    · exfalso
      have := hc r ((mem_iff hP.monic).mp hr)
      have := pow_lt_pow_left₀ this (abs_nonneg r) two_ne_zero
      rw [sq_abs] at this; linarith
    · exact h
  have neg : log (2 - goldenRatio) < 0 := log_neg (by linarith) (by linarith)
  have z := all_zero (s := (val P).roots) (f := fun r => log (r ^ 2)) (fun r hr => by rw [e r hr]; exact neg.le) s0.ge
    ρ ((mem_iff hP.monic).mpr hρ)
  rw [e ρ ((mem_iff hP.monic).mpr hρ)] at z
  linarith

/-- Egy ±1 arány leválasztható. -/
lemma strip {P : ℤ[X]} (hP : Szabaly P) {ε : ℤ} (h : P.eval ε = 0) :
    ∃ Q, Szabaly Q ∧ P = (X - C ε) * Q ∧ Q.natDegree < P.natDegree := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h
  have mQ : Q.Monic := (monic_X_sub_C ε).of_mul_monic_left (hQ ▸ hP.monic)
  refine ⟨Q, ⟨mQ, ?_, ?_⟩, hQ, ?_⟩
  · have := hP.egyseg
    rw [hQ, mul_coeff_zero] at this
    exact (isUnit_of_mul_isUnit_right this)
  · refine hP.valodi.of_dvd (val_monic hP.monic).ne_zero ?_
    exact ⟨val (X - C ε), by rw [val, hQ, Polynomial.map_mul, mul_comm]⟩
  · rw [hQ, (monic_X_sub_C ε).natDegree_mul mQ, natDegree_X_sub_C]; omega

/-- **Főtétel.** Egész, megfordítható, csupa valódi irányú szabályban, bármilyen hosszú az emlékezete,
ha van növekedés, akkor van legalább φ arányú növekedés. -/
theorem main {P : ℤ[X]} (hP : Szabaly P) {ρ : ℝ} (hρ : Gyok P ρ) (h1 : 1 < |ρ|) :
    ∃ r, Gyok P r ∧ goldenRatio ≤ |r| := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have go : ∀ ε : ℤ, IsUnit ε → P.eval ε = 0 → ∃ r, Gyok P r ∧ goldenRatio ≤ |r| := by
      intro ε hε h
      obtain ⟨Q, sQ, eQ, dQ⟩ := strip hP h
      have ev : ∀ x, (val P).eval x = (x - ε) * (val Q).eval x := fun x => by
        rw [val, eQ, Polynomial.map_mul, eval_mul]; simp
      have gQ : Gyok Q ρ := by
        have := hρ
        unfold Gyok at this ⊢
        rw [ev] at this
        rcases mul_eq_zero.mp this with h' | h'
        · exfalso
          have e1 : |(ε : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.mp hε
          rw [show ρ = ε by linarith, e1] at h1; exact lt_irrefl _ h1
        · exact h'
      obtain ⟨r, hr, hg⟩ := ih Q.natDegree (hn ▸ dQ) sQ gQ rfl
      exact ⟨r, by unfold Gyok at hr ⊢; rw [ev, hr, mul_zero], hg⟩
    by_cases a : P.eval 1 = 0
    · exact go 1 isUnit_one a
    by_cases b : P.eval (-1) = 0
    · exact go (-1) isUnit_one.neg b
    exact core hP a b hρ

/-! ### 5. Az első -/

/-- A lehetséges növekedési arányok: egy ilyen szabály legnagyobb aránya. -/
def Aranyok : Set ℝ := {g | 1 < g ∧ ∃ P, Szabaly P ∧ Gyok P g ∧ ∀ r, Gyok P r → |r| ≤ g}

lemma two_term {b : ℝ} {m e : ℤ} (he : e = 1 ∨ e = -1) (h1 : 1 < b) (h : b ^ 2 = m * b + e) : b ∈ Aranyok := by
  have c0 : (X ^ 2 - C m * X - C e : ℤ[X]) = X ^ 2 + (C (-m) * X + C (-e)) := by simp; ring
  have ev : ∀ x : ℝ, (val (X ^ 2 - C m * X - C e)).eval x = x ^ 2 - m * x - e := fun x => by simp [val]
  have deg : (C (-m) * X + C (-e) : ℤ[X]).degree < 2 := lt_of_le_of_lt degree_linear_le (by norm_num)
  have mo : (X ^ 2 - C m * X - C e : ℤ[X]).Monic := by rw [c0]; exact monic_X_pow_add (n := 2) deg
  have rb : (val (X ^ 2 - C m * X - C e)).eval b = 0 := by rw [ev]; linarith
  have e2 : (e : ℝ) = 1 ∨ (e : ℝ) = -1 := by rcases he with h | h <;> simp [h]
  refine ⟨h1, _, ⟨mo, ?_, ?_⟩, rb, ?_⟩
  · have : (X ^ 2 - C m * X - C e : ℤ[X]).coeff 0 = -e := by simp
    rw [this]; rcases he with h | h <;> simp [h]
  · refine Splits.of_natDegree_eq_two ?_ rb
    rw [val, mo.natDegree_map]
    compute_degree!
  · intro r hr
    unfold Gyok at hr
    rw [ev] at hr
    rcases mul_eq_zero.mp (show (r - b) * (r + b - m) = 0 by linear_combination hr - h) with h' | h'
    · rw [show r = b by linarith, abs_of_pos (by linarith)]
    · have : r * b = -e := by rw [show r = m - b by linarith]; linear_combination -h
      have a : |r| * b = 1 := by
        rw [← abs_of_pos (by linarith : 0 < b), ← abs_mul, this, abs_neg]
        rcases e2 with h | h <;> simp [h]
      nlinarith [abs_nonneg r]

/-- **Az első arány a φ.** -/
theorem first : IsLeast Aranyok goldenRatio := by
  constructor
  · exact two_term (m := 1) (e := 1) (Or.inl rfl) one_lt_goldenRatio (by push_cast; linarith [goldenRatio_sq])
  · rintro g ⟨h1, P, hP, hg, hmax⟩
    obtain ⟨r, hr, h⟩ := main hP hg (by rwa [abs_of_pos (by linarith)])
    exact h.trans (hmax r hr)

/-- A lépések ennek az esetei. -/
theorem steps_sub : Arany.Lepesek ⊆ Aranyok := by
  rintro b ⟨h1, m, e, he, h⟩
  exact two_term he h1 h

/-- Kölcsönös (szimmetrikus), megfordítható egész számlálás: minden iránya magától valódi. -/
theorem symm_rule {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hs : M.IsSymm) (hu : IsUnit M.det) : Szabaly M.charpoly := by
  refine ⟨M.charpoly_monic, ?_, ?_⟩
  · rw [M.det_eq_sign_charpoly_coeff] at hu
    exact isUnit_of_mul_isUnit_right hu
  · have hh : (M.map (Int.castRingHom ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, hs.eq]
    rw [val, ← Matrix.charpoly_map, hh.charpoly_eq]
    exact Splits.prod fun i _ => Splits.X_sub_C _

lemma gyok_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {r : ℝ} :
    Gyok M.charpoly r ↔ ∃ w ≠ 0, Matrix.mulVec (M.map (Int.castRingHom ℝ)) w = r • w := by
  unfold Gyok
  rw [val, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, eq_comm]
  have : Matrix.mulVec (Matrix.scalar (Fin n) r) w = r • w := by ext i; simp [Matrix.scalar_apply]
  rw [this]

/-- Nemnegatív mátrixnál a pozitív irányhoz tartozó arány a legnagyobb. -/
lemma perron {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) {v w : Fin n → ℝ} {g r : ℝ}
    (hv : ∀ i, 0 < v i) (h1 : A.mulVec v = g • v) (hw : w ≠ 0) (h2 : A.mulVec w = r • w) : |r| ≤ g := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |w i| / v i
  set c := |w i| / v i with hc
  have cp : 0 < c := lt_of_lt_of_le (div_pos (abs_pos.mpr hj) (hv j)) (hi j)
  have le : ∀ k, |w k| ≤ c * v k := fun k => (div_le_iff₀ (hv k)).mp (hi k)
  have wi : |w i| = c * v i := by rw [hc, div_mul_cancel₀ _ (hv i).ne']
  have a := congrFun h1 i
  have b := congrFun h2 i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at a b
  have : |r| * |w i| ≤ c * (g * v i) := by
    rw [← abs_mul, ← b, ← a, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hA i k)]
    calc A i k * |w k| ≤ A i k * (c * v k) := mul_le_mul_of_nonneg_left (le k) (hA i k)
      _ = c * (A i k * v k) := by ring
  rw [wi] at this
  have q : 0 < c * v i := mul_pos cp (hv i)
  exact le_of_mul_le_mul_right (by linarith : |r| * (c * v i) ≤ g * (c * v i)) q

/-- A pontok is ennek az esetei. -/
theorem points_sub : Megfordit.SzigoruPontok ⊆ Aranyok := by
  rintro d ⟨h1, k, J, hk, hJ, hu, rfl⟩
  have hs : (Megfordit.N k J).IsSymm := by
    ext a c
    simp only [Matrix.transpose_apply, Megfordit.N, Horizont.adm]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  have e := Megfordit.mulVec_vec (r := 0) hJ (by omega : 0 < k + 1)
  rw [← Megfordit.qd_lam] at e
  refine ⟨h1, _, symm_rule hs hu, gyok_iff.mpr ⟨_, Megfordit.vec_ne (by omega), e⟩, fun r hr => ?_⟩
  obtain ⟨w, hw, h2⟩ := gyok_iff.mp hr
  refine perron (fun i j => ?_) (fun i => ?_) e hw h2
  · change 0 ≤ ((Megfordit.N k J i j : ℤ) : ℝ)
    unfold Megfordit.N; split_ifs <;> simp
  · unfold Megfordit.vec Megfordit.th
    apply sin_pos_of_pos_of_lt_pi
    · have := pi_pos; positivity
    · have : ((i : ℕ) : ℝ) + 1 < k + 2 := by exact_mod_cast (by omega : (i : ℕ) + 1 < k + 2)
      have hp := pi_pos
      rw [Nat.cast_zero, zero_add, one_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-! ### 6. Minden mérce ugyanazt mondja -/

/-- **Egy ok, minden mérce.** Bármely mérce, amely az aránnyal szigorúan nő, a φ-t teszi az első helyre, és csak azt. -/
theorem every_measure {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0)) {g : ℝ} (hg : g ∈ Aranyok) :
    f goldenRatio ≤ f g ∧ (f g = f goldenRatio → g = goldenRatio) := by
  have m : ∀ {x}, 0 < x → x ∈ Set.Ioi (0 : ℝ) := fun h => h
  have g0 : 0 < g := by linarith [hg.1]
  exact ⟨hf.monotoneOn (m goldenRatio_pos) (m g0) (first.2 hg), fun h => hf.injOn (m g0) (m goldenRatio_pos) h⟩

/-- **Az arány-axiómából:** az arányok bármely összeadódó, növekvő mértéke szerint a φ az első. -/
theorem ratio_axiom {S : ℝ → ℝ} (_mul : ∀ x y, 0 < x → 0 < y → S (x * y) = S x + S y)
    (mono : ∀ x y, 0 < x → x < y → S x < S y) {g : ℝ} (hg : g ∈ Aranyok) :
    S goldenRatio ≤ S g ∧ (S g = S goldenRatio → g = goldenRatio) :=
  every_measure (fun x hx y _ h => mono x y hx h) hg

/-! ### 7. Mindhárom feltétel kell -/

/-- Megfordíthatóság nélkül: a √2 kisebb (x² = 2). -/
theorem without_reversible : (val (X ^ 2 - C 2)).Splits ∧ (val (X ^ 2 - C 2)).eval √2 = 0 ∧ 1 < √2 ∧ √2 < goldenRatio := by
  have r : (val (X ^ 2 - C 2)).eval √2 = 0 := by simp [val]
  refine ⟨Splits.of_natDegree_eq_two ?_ r, r, ?_, ?_⟩
  · rw [val, (monic_X_pow_sub_C (2 : ℤ) two_ne_zero).natDegree_map]; exact natDegree_X_pow_sub_C (n := 2) (a := (2 : ℤ))
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' goldenRatio_pos, goldenRatio_sq]; linarith [one_lt_goldenRatio]

/-- Egész számok nélkül: 3/2 kisebb, pedig megfordítható és csupa valódi irányú (x² = (13/6)x − 1). -/
theorem without_integer : ((3 / 2 : ℝ)) ^ 2 = 13 / 6 * (3 / 2) - 1 ∧ (3 / 2 : ℝ) < goldenRatio := by
  refine ⟨by norm_num, ?_⟩
  have g := goldenRatio_sq
  have := goldenRatio_pos
  nlinarith

/-- Ha forgó irány is lehet: x³ = x + 1 (Padovan) egész és megfordítható, nő, de minden aránya φ alatt van. -/
theorem without_real : (∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ + 1) ∧ ∀ z : ℂ, z ^ 3 = z + 1 → ‖z‖ < goldenRatio := by
  constructor
  · have c : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 2) := by fun_prop
    obtain ⟨x, hx, h⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) c
      (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
    simp only at h
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, by linarith⟩
    rintro rfl; norm_num at h
  · intro z hz
    by_contra hc
    push Not at hc
    have n : ‖z‖ ^ 3 ≤ ‖z‖ + 1 := by
      rw [← norm_pow, hz]; exact (norm_add_le z 1).trans (by simp)
    have g := goldenRatio_sq
    have g1 := one_lt_goldenRatio
    have a := pow_le_pow_left₀ goldenRatio_pos.le hc 2
    nlinarith [mul_le_mul_of_nonneg_right a (norm_nonneg z)]

end MiertElso

#print axioms MiertElso.main
#print axioms MiertElso.tight
#print axioms MiertElso.first
#print axioms MiertElso.steps_sub
#print axioms MiertElso.symm_rule
#print axioms MiertElso.points_sub
#print axioms MiertElso.every_measure
#print axioms MiertElso.ratio_axiom
#print axioms MiertElso.without_reversible
#print axioms MiertElso.without_integer
#print axioms MiertElso.without_real
