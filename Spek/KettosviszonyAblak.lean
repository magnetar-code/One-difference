/-
  KettosviszonyAblak.lean
  Az „Egyetlen szám” tétel ablak-része: a kettősviszony
    K = (1 - t^(x+y)) (1 - t^(y+z)) / ((1 - t^(x+y+z)) (1 - t^y))
  minden valós t-re, ha 0 < |t| ≤ 1/φ², egyértelműen megadja y-t és az {x, z} párt.
  (1/φ² = (3 - √5)/2; a feltétel negatív t-re t² + 3t + 1 ≥ 0, pozitív t-re t² - 3t + 1 ≥ 0.)
  A levezetés: ChatGPT (GPT-6), 2026-12-14; ellenőrzés és formalizálás: Opus (Claude Opus 5.5), Opus_R8.
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

namespace KettosviszonyAblak

/-- A négy hányadospont kettősviszonya a lépésközökkel kifejezve. -/
noncomputable def K (t : ℝ) (x y z : ℕ) : ℝ :=
  (1 - t ^ (x + y)) * (1 - t ^ (y + z)) / ((1 - t ^ (x + y + z)) * (1 - t ^ y))

/-- Segédmennyiség: K - 1 = t^y · C / (1 - t^y). -/
noncomputable def C (t : ℝ) (x y z : ℕ) : ℝ :=
  (1 - t ^ x) * (1 - t ^ z) / (1 - t ^ (x + y + z))

/-- A kisebb szélső köz kiolvasásához: 1 - C = t^m · H. -/
noncomputable def H (t : ℝ) (m y d : ℕ) : ℝ :=
  (1 + t ^ d - (1 + t ^ y) * t ^ (m + d)) / (1 - t ^ (m + y + (m + d)))

/-! ## Általános segédtételek (0 < |t| < 1) -/

lemma pow_bounds {t : ℝ} (ht : |t| < 1) {k n : ℕ} (h : k ≤ n) :
    -(|t| ^ k) ≤ t ^ n ∧ t ^ n ≤ |t| ^ k := by
  apply abs_le.mp
  rw [abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg t) ht.le h

lemma pos_one_sub_pow {t : ℝ} (ht : |t| < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < 1 - t ^ n := by
  have h1 : |t| ^ n < 1 := pow_lt_one₀ (abs_nonneg t) ht (by omega)
  have h2 := (pow_bounds ht (le_refl n)).2
  linarith

lemma K_symm (t : ℝ) (x y z : ℕ) : K t x y z = K t z y x := by
  unfold K
  rw [show z + y + x = x + y + z by omega, show z + y = y + z by omega,
    show y + x = x + y by omega]
  ring

lemma C_symm (t : ℝ) (x y z : ℕ) : C t x y z = C t z y x := by
  unfold C
  rw [show z + y + x = x + y + z by omega]
  ring

lemma K_sub_one {t : ℝ} (ht : |t| < 1) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    K t x y z - 1 = t ^ y * (C t x y z / (1 - t ^ y)) := by
  have h1 := (pos_one_sub_pow ht (n := x + y + z) (by omega)).ne'
  have h2 := (pos_one_sub_pow ht hy).ne'
  unfold K C
  field_simp
  ring

lemma C_eq_of_K_eq {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) {x y z x' z' : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hx' : 1 ≤ x') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y z') : C t x y z = C t x' y z' := by
  have e1 := K_sub_one ht hx hy hz
  have e2 := K_sub_one ht hx' hy hz'
  have hv := (pos_one_sub_pow ht hy).ne'
  have h3 : t ^ y * (C t x y z / (1 - t ^ y)) = t ^ y * (C t x' y z' / (1 - t ^ y)) := by
    rw [← e1, ← e2, h]
  exact (div_left_inj₀ hv).mp (mul_left_cancel₀ (pow_ne_zero y ht0) h3)

lemma C_minmax (t : ℝ) (x y z : ℕ) : C t x y z = C t (min x z) y (max x z) := by
  rcases le_total x z with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, C_symm]

lemma B_eq {t : ℝ} (ht : |t| < 1) {m y d : ℕ} (hm : 1 ≤ m) :
    1 - C t m y (m + d) = t ^ m * H t m y d := by
  have h1 := (pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)).ne'
  unfold C H
  field_simp
  ring

/-- A nagyobb szélső köz: ha y és m ismert, C-ből M egyértelmű (1. lemma). -/
lemma C_inj_right {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) {m y M M' : ℕ} (hm : 1 ≤ m)
    (hy : 1 ≤ y) (h : C t m y M = C t m y M') : M = M' := by
  unfold C at h
  have h1 := pos_one_sub_pow ht hm
  have h2 := pos_one_sub_pow ht (n := m + y + M) (by omega)
  have h3 := pos_one_sub_pow ht (n := m + y + M') (by omega)
  have hc := pos_one_sub_pow ht (n := m + y) (by omega)
  rw [div_eq_div_iff h2.ne' h3.ne', pow_add t (m + y) M, pow_add t (m + y) M'] at h
  have key : (1 - t ^ m) * ((t ^ M - t ^ M') * (t ^ (m + y) - 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp key with h4 | h4
  · linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · have h6 : |t| ^ M = |t| ^ M' := by rw [← abs_pow, ← abs_pow, sub_eq_zero.mp h5]
    have ha : 0 < |t| := abs_pos.mpr ht0
    exact pow_right_injective₀ ha (ne_of_lt ht) h6
  · linarith

/-! ## Az ablakok szétválása -/

/-- Negatív t: ha X = t^n·h = t^n'·h', és r < h, h' < 1/r (r = -t), akkor n = n'. -/
lemma neg_window {t : ℝ} (h0 : t < 0) (h1 : -1 < t) {n n' : ℕ} {h h' : ℝ}
    (hh : -t < h) (hh2 : -t * h < 1) (hh' : -t < h') (hh2' : -t * h' < 1)
    (heq : t ^ n * h = t ^ n' * h') : n = n' := by
  have key : ∀ {n n' : ℕ} {h h' : ℝ}, -t < h → -t < h' → -t * h' < 1 →
      t ^ n * h = t ^ n' * h' → n < n' → False := by
    intro n n' h h' hh hh' hh2' heq hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hpos : 0 < h := by linarith
    have hpos' : 0 < h' := by linarith
    have ht0 : t ^ n ≠ 0 := pow_ne_zero _ h0.ne
    have e : h = t ^ (k + 1) * h' := by
      have h3 : t ^ n * h = t ^ n * (t ^ (k + 1) * h') := by rw [heq]; ring
      exact mul_left_cancel₀ ht0 h3
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [zero_add, pow_one] at e
      nlinarith [mul_neg_of_neg_of_pos h0 hpos']
    · have habs : |h| = |t| ^ (k + 1) * h' := by
        rw [e, abs_mul, abs_pow, abs_of_pos hpos']
      rw [abs_of_pos hpos, abs_of_neg h0] at habs
      have hr1 : (-t) ^ k ≤ -t := by
        simpa using pow_le_pow_of_le_one (by linarith : (0:ℝ) ≤ -t) (by linarith : -t ≤ 1) hk
      have e2 : (-t) ^ (k + 1) * h' = (-t) ^ k * (-t * h') := by ring
      have hpk : 0 < (-t) ^ k := pow_pos (by linarith) k
      have h4 : (-t) ^ k * (-t * h') < (-t) ^ k := by
        have := mul_lt_mul_of_pos_left hh2' hpk
        linarith
      linarith
  rcases lt_trichotomy n n' with hlt | hn | hgt
  · exact (key hh hh' hh2' heq hlt).elim
  · exact hn
  · exact (key hh' hh hh2 heq.symm hgt).elim

/-- Pozitív t: ha X = t^n·h = t^n'·h', 1 < h, h' < β és t·β ≤ 1, akkor n = n'. -/
lemma pos_window {t β : ℝ} (h0 : 0 < t) (h1 : t < 1) (hβ : t * β ≤ 1) {n n' : ℕ} {h h' : ℝ}
    (hh : 1 < h) (hhb : h < β) (hh' : 1 < h') (hhb' : h' < β)
    (heq : t ^ n * h = t ^ n' * h') : n = n' := by
  have key : ∀ {n n' : ℕ} {h h' : ℝ}, 1 < h → 1 < h' → h' < β →
      t ^ n * h = t ^ n' * h' → n < n' → False := by
    intro n n' h h' hh hh' hhb' heq hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have ht0 : t ^ n ≠ 0 := pow_ne_zero _ h0.ne'
    have e : h = t ^ (k + 1) * h' := by
      have h3 : t ^ n * h = t ^ n * (t ^ (k + 1) * h') := by rw [heq]; ring
      exact mul_left_cancel₀ ht0 h3
    have hk : t ^ (k + 1) ≤ t := by
      simpa using pow_le_pow_of_le_one h0.le h1.le (by omega : 1 ≤ k + 1)
    have hp : 0 < t ^ (k + 1) := pow_pos h0 _
    have i1 : t ^ (k + 1) * h' < t ^ (k + 1) * β := mul_lt_mul_of_pos_left hhb' hp
    have i2 : t ^ (k + 1) * β ≤ t * β := mul_le_mul_of_nonneg_right hk (by linarith)
    linarith
  rcases lt_trichotomy n n' with hlt | hn | hgt
  · exact (key hh hh' hhb' heq hlt).elim
  · exact hn
  · exact (key hh' hh hhb heq.symm hgt).elim

/-! ## Negatív oldal: -1/φ² ≤ t < 0, azaz t² + 3t + 1 ≥ 0 -/

lemma neg_small {t : ℝ} (h0 : t < 0) (h1 : -1 < t) (hq : 0 ≤ t ^ 2 + 3 * t + 1) :
    -t ≤ 382 / 1000 := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (by linarith : (0:ℝ) < -t - 382 / 1000) (by linarith : (0:ℝ) < 1 + t)]

lemma neg_pow_le_sq {t : ℝ} (h0 : t < 0) (ht : |t| < 1) {n : ℕ} (hn : 1 ≤ n) :
    t ^ n ≤ t ^ 2 := by
  rcases Nat.even_or_odd n with he | ho
  · have h2 : 2 ≤ n := by obtain ⟨k, hk⟩ := he; omega
    have := (pow_bounds ht h2).2
    rwa [even_two.pow_abs] at this
  · have := Odd.pow_neg ho h0
    nlinarith [sq_nonneg t]

lemma neg_pow_le_four {t : ℝ} (h0 : t < 0) (ht : |t| < 1) {n : ℕ} (hn : 3 ≤ n) :
    t ^ n ≤ t ^ 4 := by
  rcases Nat.even_or_odd n with he | ho
  · have h2 : 4 ≤ n := by obtain ⟨k, hk⟩ := he; omega
    have := (pow_bounds ht h2).2
    rwa [(by decide : Even 4).pow_abs] at this
  · have := Odd.pow_neg ho h0
    nlinarith [pow_two_nonneg (t ^ 2)]

lemma neg_J_bounds {t : ℝ} (h0 : t < 0) (h1 : -1 < t) (hq : 0 ≤ t ^ 2 + 3 * t + 1)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    -t < C t x y z / (1 - t ^ y) ∧ -t * (C t x y z / (1 - t ^ y)) < 1 := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hab : |t| = -t := abs_of_neg h0
  have hS : 3 ≤ x + y + z := by omega
  -- a = t^x, b = t^z, v = t^y, s = t^S
  have ha1 := (pow_bounds ht hx).1
  have ha2 := neg_pow_le_sq h0 ht hx
  have hb1 := (pow_bounds ht hz).1
  have hb2 := neg_pow_le_sq h0 ht hz
  have hv1 := (pow_bounds ht hy).1
  have hv2 := neg_pow_le_sq h0 ht hy
  have hs1 := (pow_bounds ht hS).1
  have hs2 := neg_pow_le_four h0 ht hS
  rw [hab, pow_one] at ha1 hb1 hv1
  rw [hab] at hs1
  have hden1 := pos_one_sub_pow ht (n := x + y + z) (by omega)
  have hden2 := pos_one_sub_pow ht hy
  have hden : 0 < (1 - t ^ (x + y + z)) * (1 - t ^ y) := mul_pos hden1 hden2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht42 : t ^ 4 < t ^ 2 := by nlinarith [sq_nonneg t, pow_pos (by nlinarith : (0:ℝ) < t ^ 2) 2]
  -- polinom-egyenlőtlenségek
  have e2 : (1 + t) ^ 2 ≥ -t := by nlinarith
  have i1 : (1 + t) ^ 2 * (1 - t) ^ 2 ≥ (-t) * (1 - t) ^ 2 :=
    mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
  have hnum_lo : (1 - t ^ 2) ^ 2 ≤ (1 - t ^ x) * (1 - t ^ z) := by
    have := mul_le_mul (by linarith : 1 - t ^ 2 ≤ 1 - t ^ x) (by linarith : 1 - t ^ 2 ≤ 1 - t ^ z)
      (by linarith) (by linarith)
    nlinarith
  have hnum_hi : (1 - t ^ x) * (1 - t ^ z) ≤ (1 - t) ^ 2 := by
    have := mul_le_mul (by linarith : 1 - t ^ x ≤ 1 - t) (by linarith : 1 - t ^ z ≤ 1 - t)
      (by linarith) (by linarith)
    nlinarith
  have hc3 : -(-t) ^ 3 = t ^ 3 := by ring
  rw [C, div_div]
  constructor
  · rw [lt_div_iff₀ hden]
    have hden_hi : (1 - t ^ (x + y + z)) * (1 - t ^ y) ≤ (1 - t ^ 3) * (1 - t) := by
      apply mul_le_mul <;> nlinarith
    have hpoly : -t * ((1 - t ^ 3) * (1 - t)) < (1 - t ^ 2) ^ 2 := by
      have i2 : 0 < t ^ 2 * (1 - t) * (1 - t ^ 2) :=
        mul_pos (mul_pos (by nlinarith) (by linarith)) (by linarith)
      nlinarith
    nlinarith
  · rw [mul_div_assoc', div_lt_one hden]
    have hden_lo : (1 - t ^ 2) * (1 - t ^ y) < (1 - t ^ (x + y + z)) * (1 - t ^ y) :=
      mul_lt_mul_of_pos_right (by linarith) hden2
    have hden_lo2 : (1 - t ^ 2) * (1 - t ^ 2) ≤ (1 - t ^ 2) * (1 - t ^ y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : -t * ((1 - t ^ x) * (1 - t ^ z)) ≤ -t * (1 - t) ^ 2 :=
      mul_le_mul_of_nonneg_left hnum_hi (by linarith)
    nlinarith

lemma neg_H_bounds {t : ℝ} (h0 : t < 0) (h1 : -1 < t) (hq : 0 ≤ t ^ 2 + 3 * t + 1)
    {m y d : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) :
    -t < H t m y d ∧ -t * H t m y d < 1 := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hab : |t| = -t := abs_of_neg h0
  have hr := neg_small h0 h1 hq
  have hr0 : 0 < -t := by linarith
  have p2 : (-t) ^ 2 ≤ (382 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hr0.le hr 2
  have p3 : (-t) ^ 3 ≤ (382 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hr0.le hr 3
  have p4 : (-t) ^ 4 ≤ (382 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hr0.le hr 4
  have p5 : (-t) ^ 5 ≤ (382 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ hr0.le hr 5
  have hv1 := (pow_bounds ht hy).1
  have hv2 := neg_pow_le_sq h0 ht hy
  rw [hab, pow_one] at hv1
  have ht2 : t ^ 2 < -t := by nlinarith
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  unfold H
  rw [lt_div_iff₀ hden, mul_div_assoc', div_lt_one hden]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp only [pow_zero, add_zero]
    have hw : |t ^ m| ≤ -t := by
      have := (abs_le.mpr (pow_bounds ht hm)); rwa [hab, pow_one] at this
    have hprod : |(1 + t ^ y) * t ^ m| ≤ (1 - t) * (-t) := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + t ^ y)]
      exact mul_le_mul (by linarith) hw (abs_nonneg _) (by linarith)
    obtain ⟨hp1, hp2⟩ := abs_le.mp hprod
    have hS : 3 ≤ m + y + m := by omega
    have hs1 := (pow_bounds ht hS).1
    have hs2 := neg_pow_le_four h0 ht hS
    rw [hab] at hs1
    constructor
    · have : -t * (1 - t ^ (m + y + m)) ≤ -t * (1 + (-t) ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      nlinarith
    · have : -t * (1 + 1 - (1 + t ^ y) * t ^ m) ≤ -t * (2 + (1 - t) * (-t)) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      nlinarith
  · have he1 := (pow_bounds ht hd).1
    have he2 := neg_pow_le_sq h0 ht hd
    rw [hab, pow_one] at he1
    have hw : |t ^ (m + d)| ≤ t ^ 2 := by
      have := (abs_le.mpr (pow_bounds ht (by omega : 2 ≤ m + d)))
      rwa [even_two.pow_abs] at this
    have hprod : |(1 + t ^ y) * t ^ (m + d)| ≤ (1 - t) * t ^ 2 := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + t ^ y)]
      exact mul_le_mul (by linarith) hw (abs_nonneg _) (by linarith)
    obtain ⟨hp1, hp2⟩ := abs_le.mp hprod
    have hS : 4 ≤ m + y + (m + d) := by omega
    have hs := abs_le.mp (by
      have := abs_le.mpr (pow_bounds ht hS)
      rwa [(by decide : Even 4).pow_abs] at this)
    obtain ⟨hs1, hs2⟩ := hs
    constructor
    · have : -t * (1 - t ^ (m + y + (m + d))) ≤ -t * (1 + t ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      nlinarith
    · have : -t * (1 + t ^ d - (1 + t ^ y) * t ^ (m + d)) ≤ -t * (1 + t ^ 2 + (1 - t) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      nlinarith

/-- **Negatív ablak-tétel.** Ha -1/φ² ≤ t < 0 (azaz t² + 3t + 1 ≥ 0), akkor
K egyetlen értéke megadja y-t és az {x, z} párt. -/
theorem neg_injective {t : ℝ} (h0 : t < 0) (h1 : -1 < t) (hq : 0 ≤ t ^ 2 + 3 * t + 1)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hyy : y = y' := by
    have e1 := K_sub_one ht hx hy hz
    have e2 := K_sub_one ht hx' hy' hz'
    obtain ⟨a1, a2⟩ := neg_J_bounds h0 h1 hq hx hy hz
    obtain ⟨b1, b2⟩ := neg_J_bounds h0 h1 hq hx' hy' hz'
    exact neg_window h0 h1 a1 a2 b1 b2 (by rw [← e1, ← e2, h])
  subst hyy
  have hC := C_eq_of_K_eq ht h0.ne hx hy hz hx' hz' h
  rw [C_minmax t x y z, C_minmax t x' y z'] at hC
  have hm1 : 1 ≤ min x z := le_min hx hz
  have hm1' : 1 ≤ min x' z' := le_min hx' hz'
  have hmm : min x z = min x' z' := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (min_le_max : min x z ≤ max x z)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (min_le_max : min x' z' ≤ max x' z')
    have hB : 1 - C t (min x z) y (max x z) = 1 - C t (min x' z') y (max x' z') := by rw [hC]
    rw [hd, hd', B_eq ht hm1, B_eq ht hm1'] at hB
    obtain ⟨a1, a2⟩ := neg_H_bounds h0 h1 hq (d := d) hm1 hy
    obtain ⟨b1, b2⟩ := neg_H_bounds h0 h1 hq (d := d') hm1' hy
    exact neg_window h0 h1 a1 a2 b1 b2 hB
  rw [← hmm] at hC
  have hMM := C_inj_right ht h0.ne hm1 hy hC
  refine ⟨rfl, ?_⟩
  omega

/-! ## Pozitív oldal: 0 < t ≤ 1/φ², azaz t² - 3t + 1 ≥ 0 -/

lemma pos_small {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hq : 0 ≤ t ^ 2 - 3 * t + 1) :
    t ≤ 382 / 1000 := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (by linarith : (0:ℝ) < t - 382 / 1000) (by linarith : (0:ℝ) < 1 - t)]

lemma pos_pow_bounds {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < t ^ n ∧ t ^ n ≤ t := by
  refine ⟨pow_pos h0 n, ?_⟩
  simpa using pow_le_pow_of_le_one h0.le h1.le hn

/-- A kulcsegyenlőtlenség (monotonitás helyett, két lépésben). -/
lemma pos_core {t a b v : ℝ} (h1 : t < 1) (ha0 : 0 < a) (hat : a ≤ t) (hb0 : 0 < b) (hbt : b ≤ t)
    (hv0 : 0 < v) (hvt : v ≤ t) :
    (1 - t) ^ 2 * (1 - a * b * v) ≤ (1 - a) * (1 - b) * (1 - t ^ 2 * v) := by
  have ht0 : 0 < t := lt_of_lt_of_le ha0 hat
  have hbv : b * v ≤ t ^ 2 := by nlinarith
  have hQ : 0 ≤ (1 - b) * (1 - t ^ 2 * v) - (1 - t) ^ 2 * (b * v) := by
    have i1 : (1 - t) * (1 - t ^ 3) ≤ (1 - b) * (1 - t ^ 2 * v) := by
      apply mul_le_mul <;> nlinarith
    have i2 : (1 - t) ^ 2 * (b * v) ≤ (1 - t) ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_left hbv (sq_nonneg _)
    nlinarith
  have e : (1 - a) * (1 - b) * (1 - t ^ 2 * v) - (1 - t) ^ 2 * (1 - a * b * v)
      = (t - a) * ((1 - b) * (1 - t ^ 2 * v) - (1 - t) ^ 2 * (b * v))
        + (1 - t) * (t - b) * (1 - t * v) := by ring
  have i3 : 0 ≤ (t - a) * ((1 - b) * (1 - t ^ 2 * v) - (1 - t) ^ 2 * (b * v)) :=
    mul_nonneg (by linarith) hQ
  have i4 : 0 ≤ (1 - t) * (t - b) * (1 - t * v) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  linarith

lemma pos_D_low {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    t ^ y * ((1 - t) ^ 2 / ((1 - t ^ (y + 2)) * (1 - t ^ y))) ≤ t ^ y * (C t x y z / (1 - t ^ y)) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  obtain ⟨ha0, ha⟩ := pos_pow_bounds h0 h1 hx
  obtain ⟨hb0, hb⟩ := pos_pow_bounds h0 h1 hz
  obtain ⟨hv0, hv⟩ := pos_pow_bounds h0 h1 hy
  have hd1 := pos_one_sub_pow ht (n := y + 2) (by omega)
  have hd2 := pos_one_sub_pow ht hy
  have hd3 := pos_one_sub_pow ht (n := x + y + z) (by omega)
  apply mul_le_mul_of_nonneg_left _ (pow_pos h0 y).le
  rw [C, div_div, div_le_div_iff₀ (mul_pos hd1 hd2) (mul_pos hd3 hd2)]
  have core := pos_core h1 ha0 ha hb0 hb hv0 hv
  have e1 : t ^ (x + y + z) = t ^ x * t ^ z * t ^ y := by ring
  have e2 : t ^ (y + 2) = t ^ 2 * t ^ y := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_right core hd2.le
  nlinarith

lemma pos_D_up {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) :
    t ^ y * (C t x y z / (1 - t ^ y)) < t ^ y / (1 - t ^ y) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  obtain ⟨ha0, ha⟩ := pos_pow_bounds h0 h1 hx
  obtain ⟨hb0, hb⟩ := pos_pow_bounds h0 h1 hz
  obtain ⟨hv0, hv⟩ := pos_pow_bounds h0 h1 hy
  have hd2 := pos_one_sub_pow ht hy
  have hd3 := pos_one_sub_pow ht (n := x + y + z) (by omega)
  rw [mul_div_assoc']
  rw [div_lt_div_iff₀ hd2 hd2]
  apply mul_lt_mul_of_pos_right _ hd2
  have hC1 : C t x y z < 1 := by
    rw [C, div_lt_one hd3]
    have e1 : t ^ (x + y + z) = t ^ x * t ^ z * t ^ y := by ring
    rw [e1]
    nlinarith [mul_pos ha0 hb0, mul_pos (mul_pos ha0 hb0) hv0]
  nlinarith [pow_pos h0 y]

lemma pos_sep {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hq : 0 ≤ t ^ 2 - 3 * t + 1) {y : ℕ} (hy : 1 ≤ y) :
    t ^ (y + 1) / (1 - t ^ (y + 1)) < t ^ y * ((1 - t) ^ 2 / ((1 - t ^ (y + 2)) * (1 - t ^ y))) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  obtain ⟨hv0, hv⟩ := pos_pow_bounds h0 h1 hy
  have hd1 := pos_one_sub_pow ht (n := y + 2) (by omega)
  have hd2 := pos_one_sub_pow ht hy
  have hd4 := pos_one_sub_pow ht (n := y + 1) (by omega)
  rw [mul_div_assoc', div_lt_div_iff₀ hd4 (mul_pos hd1 hd2)]
  have e1 : t ^ (y + 1) = t * t ^ y := by ring
  have e2 : t ^ (y + 2) = t ^ 2 * t ^ y := by ring
  rw [e1, e2] at *
  set v := t ^ y with hvdef
  -- t v (1 - t² v)(1 - v) < v (1 - t)² (1 - t v)
  have i1 : (1 - t ^ 2 * v) * (1 - v) < 1 - t * v := by
    have : 0 < v * (1 - t + t ^ 2 - t ^ 2 * v) := by
      apply mul_pos hv0; nlinarith
    nlinarith
  have i2 : t * (1 - t * v) ≤ (1 - t) ^ 2 * (1 - t * v) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith)
  have i3 : t * ((1 - t ^ 2 * v) * (1 - v)) < t * (1 - t * v) := mul_lt_mul_of_pos_left i1 h0
  have i4 : 0 < v := hv0
  nlinarith [mul_lt_mul_of_pos_left (lt_of_lt_of_le i3 i2) hv0]

lemma pos_mono {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n ≤ n') :
    t ^ n' / (1 - t ^ n') ≤ t ^ n / (1 - t ^ n) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  have hd := pos_one_sub_pow ht hn
  have hd' := pos_one_sub_pow ht (n := n') (by omega)
  rw [div_le_div_iff₀ hd' hd]
  have := pow_le_pow_of_le_one h0.le h1.le hnn
  nlinarith

lemma pos_H_bounds {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {m y d : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) :
    1 < H t m y d ∧ H t m y d < 2 / (1 - t ^ 3) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  obtain ⟨hmu0, hmu⟩ := pos_pow_bounds h0 h1 hm
  obtain ⟨hv0, hv⟩ := pos_pow_bounds h0 h1 hy
  have he0 : 0 < t ^ d := pow_pos h0 d
  have he1 : t ^ d ≤ 1 := pow_le_one₀ h0.le h1.le
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  have hS : t ^ (m + y + (m + d)) ≤ t ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by omega)
  have ht3 : 0 < 1 - t ^ 3 := pos_one_sub_pow ht (by norm_num)
  have ew : t ^ (m + d) = t ^ m * t ^ d := by ring
  have es : t ^ (m + y + (m + d)) = t ^ m * t ^ m * t ^ y * t ^ d := by ring
  unfold H
  constructor
  · rw [one_lt_div hden, ew, es]
    have : 0 < t ^ d * (1 - t ^ m) * (1 - t ^ m * t ^ y) :=
      mul_pos (mul_pos he0 (by linarith)) (by nlinarith)
    nlinarith
  · rw [div_lt_div_iff₀ hden ht3]
    have hnum : 1 + t ^ d - (1 + t ^ y) * t ^ (m + d) < 2 := by
      rw [ew]; nlinarith [mul_pos (mul_pos hmu0 he0) (by linarith : (0:ℝ) < 1 + t ^ y)]
    have hnum0 : 0 < 1 + t ^ d - (1 + t ^ y) * t ^ (m + d) := by
      rw [ew]; nlinarith [mul_pos hmu0 he0]
    nlinarith

/-- **Pozitív ablak-tétel.** Ha 0 < t ≤ 1/φ² (azaz t < 1 és t² - 3t + 1 ≥ 0), akkor
K egyetlen értéke megadja y-t és az {x, z} párt. -/
theorem pos_injective {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hq : 0 ≤ t ^ 2 - 3 * t + 1)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  have hyy : y = y' := by
    have e1 := K_sub_one ht hx hy hz
    have e2 := K_sub_one ht hx' hy' hz'
    have hD : t ^ y * (C t x y z / (1 - t ^ y)) = t ^ y' * (C t x' y' z' / (1 - t ^ y')) := by
      rw [← e1, ← e2, h]
    have key : ∀ {x y z x' y' z' : ℕ}, 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ x' → 1 ≤ y' → 1 ≤ z' →
        t ^ y * (C t x y z / (1 - t ^ y)) = t ^ y' * (C t x' y' z' / (1 - t ^ y')) →
        y < y' → False := by
      intro x y z x' y' z' hx hy hz hx' hy' hz' hD hlt
      have a := pos_D_low h0 h1 hx hy hz
      have b := pos_D_up h0 h1 hx' hy' hz'
      have c := pos_sep h0 h1 hq hy
      have d := pos_mono h0 h1 (by omega : 1 ≤ y + 1) (by omega : y + 1 ≤ y')
      linarith
    rcases lt_trichotomy y y' with hlt | he | hgt
    · exact (key hx hy hz hx' hy' hz' hD hlt).elim
    · exact he
    · exact (key hx' hy' hz' hx hy hz hD.symm hgt).elim
  subst hyy
  have hC := C_eq_of_K_eq ht h0.ne' hx hy hz hx' hz' h
  rw [C_minmax t x y z, C_minmax t x' y z'] at hC
  have hm1 : 1 ≤ min x z := le_min hx hz
  have hm1' : 1 ≤ min x' z' := le_min hx' hz'
  have hr := pos_small h0 h1 hq
  have ht3 : 0 < 1 - t ^ 3 := pos_one_sub_pow ht (by norm_num)
  have hβ : t * (2 / (1 - t ^ 3)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one ht3]
    have p3 : t ^ 3 ≤ (382 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ h0.le hr 3
    nlinarith [pow_pos h0 3]
  have hmm : min x z = min x' z' := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (min_le_max : min x z ≤ max x z)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (min_le_max : min x' z' ≤ max x' z')
    have hB : 1 - C t (min x z) y (max x z) = 1 - C t (min x' z') y (max x' z') := by rw [hC]
    rw [hd, hd', B_eq ht hm1, B_eq ht hm1'] at hB
    obtain ⟨a1, a2⟩ := pos_H_bounds h0 h1 (d := d) hm1 hy
    obtain ⟨b1, b2⟩ := pos_H_bounds h0 h1 (d := d') hm1' hy
    exact pos_window h0 h1 hβ a1 a2 b1 b2 hB
  rw [← hmm] at hC
  have hMM := C_inj_right ht h0.ne' hm1 hy hC
  refine ⟨rfl, ?_⟩
  omega

/-! ## Következmények: az egész szabályok, amelyek nem a minimálpolinomos tételre tartoznak -/

/-- A Fibonacci aránya: t = -1/φ² = -(3 - √5)/2, éppen az ablak szélén. -/
theorem fibonacci_injective {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K (-(3 - Real.sqrt 5) / 2) x y z = K (-(3 - Real.sqrt 5) / 2) x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5a : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have s5b : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  refine neg_injective (by linarith) (by linarith) ?_ hx hy hz hx' hy' hz' h
  nlinarith

/-- t² + c t + 1 = 0, c ≥ 3 egész, -1 < t < 0 (főegyüttható 1, negatív t;
pl. Fibonacci c = 3, Pell c = 6, x² = 2x + 2: c = 4). -/
theorem monic_neg_injective {t : ℝ} {c : ℤ} (hc : 3 ≤ c) (h0 : t < 0) (h1 : -1 < t)
    (hroot : t ^ 2 + c * t + 1 = 0)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  refine neg_injective h0 h1 ?_ hx hy hz hx' hy' hz' h
  nlinarith

/-- 2t² + c t + 2 = 0, c ≥ 6 egész, -1 < t < 0 (főegyüttható 2, negatív t; c = 5 a t = -1/2). -/
theorem two_neg_injective {t : ℝ} {c : ℤ} (hc : 6 ≤ c) (h0 : t < 0) (h1 : -1 < t)
    (hroot : 2 * t ^ 2 + c * t + 2 = 0)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have hc' : (6 : ℝ) ≤ c := by exact_mod_cast hc
  refine neg_injective h0 h1 ?_ hx hy hz hx' hy' hz' h
  nlinarith

/-- t² - c t + 1 = 0, c ≥ 3 egész, 0 < t < 1 (főegyüttható 1, pozitív t; pl. x² = 5x - 5: c = 3). -/
theorem monic_pos_injective {t : ℝ} {c : ℤ} (hc : 3 ≤ c) (h0 : 0 < t) (h1 : t < 1)
    (hroot : t ^ 2 - c * t + 1 = 0)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  refine pos_injective h0 h1 ?_ hx hy hz hx' hy' hz' h
  nlinarith

end KettosviszonyAblak
