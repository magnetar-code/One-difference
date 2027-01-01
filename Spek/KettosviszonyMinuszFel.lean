/-
  KettosviszonyMinuszFel.lean
  Az „Egyetlen szám” tétel t = -1/2 esete (a 2-adikus út).
  q = 1/t = -2, G(n) = (1 - (-2)^n)/3 egész (Jacobsthal-típusú sor), mindig páratlan.
  K(-1/2) = G(x+y)G(y+z)/(G(x+y+z)G(y)); y a K - 1 2-es kitevője, a kisebb szélső köz
  egy második 2-es kitevőből, az előjelből és egyetlen esetben a nagyságból jön ki.
  A levezetés: ChatGPT (GPT-6), 2026-12-14; ellenőrzés és formalizálás: Opus (Claude Opus 5.5), Opus_R8.
-/
import Spek.KettosviszonyAblak

namespace KettosviszonyAblak

/-- G(n) = (1 - (-2)^n)/3 rekurzióval. -/
def G : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => -G (n + 1) + 2 * G n

lemma G_closed (n : ℕ) : 3 * G n = 1 - (-2) ^ n := by
  have key : ∀ n, 3 * G n = 1 - (-2) ^ n ∧ 3 * G (n + 1) = 1 - (-2) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [G]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have : G (k + 2) = -G (k + 1) + 2 * G k := rfl
      rw [show k + 1 + 1 = k + 2 by omega, this]
      linear_combination (-1 : ℤ) * ih.2 + 2 * ih.1
  exact (key n).1

lemma G_odd {n : ℕ} (hn : 1 ≤ n) : Odd (G n) := by
  have h1 : Even ((-2 : ℤ) ^ n) := (by decide : Even (-2 : ℤ)).pow_of_ne_zero (by omega)
  have h2 : Odd (1 - (-2 : ℤ) ^ n) := (by decide : Odd (1 : ℤ)).sub_even h1
  rw [← G_closed] at h2
  rcases Int.even_or_odd (G n) with he | ho
  · exact absurd (he.mul_left 3) (Int.not_even_iff_odd.mpr h2)
  · exact ho

lemma G_ne {n : ℕ} (hn : 1 ≤ n) : G n ≠ 0 := by
  intro h; have := G_odd hn; rw [h] at this; exact absurd this (by decide)

lemma G_real (n : ℕ) : (G n : ℝ) = (1 - (-2 : ℝ) ^ n) / 3 := by
  have := G_closed n
  have h : ((3 * G n : ℤ) : ℝ) = ((1 - (-2) ^ n : ℤ) : ℝ) := by rw [this]
  push_cast at h
  linarith

lemma one_sub_half (n : ℕ) : 1 - (-1 / 2 : ℝ) ^ n = -3 * (G n : ℝ) / (-2 : ℝ) ^ n := by
  rw [G_real]
  have h2 : (-2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : (-1 / 2 : ℝ) ^ n = 1 / (-2 : ℝ) ^ n := by
    rw [show (-1 / 2 : ℝ) = 1 / (-2) by norm_num, div_pow, one_pow]
  rw [e]
  field_simp
  ring

/-- K a t = -1/2 pontban egész számok hányadosa. -/
lemma K_half {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    K (-1 / 2) x y z = (G (x + y) * G (y + z) : ℝ) / (G (x + y + z) * G y) := by
  have g1 : (G (x + y + z) : ℝ) ≠ 0 := by exact_mod_cast G_ne (by omega)
  have g2 : (G y : ℝ) ≠ 0 := by exact_mod_cast G_ne hy
  have h2 : ∀ n : ℕ, (-2 : ℝ) ^ n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  unfold K
  rw [one_sub_half, one_sub_half, one_sub_half, one_sub_half]
  have := h2 (x + y); have := h2 (y + z); have := h2 (x + y + z); have := h2 y
  field_simp
  ring

/-- C a t = -1/2 pontban: C = -3 (-2)^y G(x) G(z) / G(x+y+z). -/
lemma C_half {x y z : ℕ} (hy : 1 ≤ y) :
    C (-1 / 2) x y z = -3 * (-2 : ℝ) ^ y * (G x * G z) / G (x + y + z) := by
  have g1 : (G (x + y + z) : ℝ) ≠ 0 := by exact_mod_cast G_ne (by omega)
  have h2 : ∀ n : ℕ, (-2 : ℝ) ^ n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  unfold C
  rw [one_sub_half, one_sub_half, one_sub_half]
  have := h2 x; have := h2 z; have := h2 (x + y + z)
  field_simp
  ring

/-- A K - 1 azonosság egész számokra. -/
lemma G_identity (x y z : ℕ) :
    G (x + y) * G (y + z) = G (x + y + z) * G y + (-2) ^ y * G x * G z := by
  have h : ∀ n, (G n : ℚ) = (1 - (-2 : ℚ) ^ n) / 3 := by
    intro n
    have := G_closed n
    have h' : ((3 * G n : ℤ) : ℚ) = ((1 - (-2) ^ n : ℤ) : ℚ) := by rw [this]
    push_cast at h'
    linarith
  have : (G (x + y) * G (y + z) : ℚ) = G (x + y + z) * G y + (-2) ^ y * G x * G z := by
    rw [h, h, h, h, h, h]
    ring
  exact_mod_cast this

/-- Kettő-hatványok: 2^a·u = 2^b·w, u, w páratlan ⇒ a = b. -/
lemma two_pow_eq {a b : ℕ} {u w : ℤ} (hu : Odd u) (hw : Odd w)
    (h : 2 ^ a * u = 2 ^ b * w) : a = b := by
  have key : ∀ {a b : ℕ} {u w : ℤ}, Odd u → 2 ^ a * u = 2 ^ b * w → a < b → False := by
    intro a b u w hu h hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h2 : (2 : ℤ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
    have e : u = 2 * (2 ^ k * w) := by
      have : (2 : ℤ) ^ a * u = 2 ^ a * (2 * (2 ^ k * w)) := by rw [h]; ring
      exact mul_left_cancel₀ h2 this
    have : Even u := ⟨2 ^ k * w, by rw [e]; ring⟩
    exact Int.not_even_iff_odd.mpr hu this
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (key hu h hlt).elim
  · exact he
  · exact (key hw h.symm hgt).elim

lemma odd_ne {u : ℤ} (hu : Odd u) : u ≠ 0 := by
  rintro rfl; exact absurd hu (by decide)

lemma zero_ne {k : ℕ} {u g g' : ℤ} (hu : Odd u) (hg : g ≠ 0) (h : 0 * g' = 2 ^ k * u * g) : False := by
  have : 2 ^ k * u * g ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (odd_ne hu)) hg
  exact this (by rw [← h]; ring)

lemma neg_two_pow (n : ℕ) : (-2 : ℤ) ^ n = 2 ^ n * (-1) ^ n := by
  rw [show (-2 : ℤ) = 2 * (-1) by norm_num, mul_pow]

lemma odd_neg_one_pow (n : ℕ) : Odd ((-1 : ℤ) ^ n) := (by decide : Odd (-1 : ℤ)).pow

/-- A 2-es kitevő számlálója: N = (-2)^m + (-2)^M - (1 + (-2)^y)(-2)^(m+M). -/
def N (m y M : ℕ) : ℤ := (-2) ^ m + (-2) ^ M - (1 + (-2) ^ y) * (-2) ^ (m + M)

lemma N_eq (m y M : ℕ) : N m y M = 3 * (G (m + y + M) - 3 * G m * G M) := by
  have h : ∀ n, (G n : ℚ) = (1 - (-2 : ℚ) ^ n) / 3 := by
    intro n
    have := G_closed n
    have h' : ((3 * G n : ℤ) : ℚ) = ((1 - (-2) ^ n : ℤ) : ℚ) := by rw [this]
    push_cast at h'
    linarith
  have : (N m y M : ℚ) = 3 * (G (m + y + M) - 3 * G m * G M) := by
    unfold N
    push_cast
    rw [h, h, h]
    ring
  exact_mod_cast this

lemma even_neg_two_pow {n : ℕ} (hn : 1 ≤ n) : Even ((-2 : ℤ) ^ n) :=
  (by decide : Even (-2 : ℤ)).pow_of_ne_zero (by omega)

/-- (a) különböző szélső közök: N = 2^m · páratlan. -/
lemma N_case_a {m y d : ℕ} (hd : 1 ≤ d) : ∃ u : ℤ, Odd u ∧ N m y (m + d) = 2 ^ m * u := by
  refine ⟨(-1) ^ m * (1 + (-2) ^ d - (1 + (-2) ^ y) * (-2) ^ (m + d)), ?_, ?_⟩
  · apply (odd_neg_one_pow m).mul
    apply Odd.sub_even ((by decide : Odd (1 : ℤ)).add_even (even_neg_two_pow hd))
    exact (even_neg_two_pow (by omega)).mul_left _
  · have e : N m y (m + d) = (-2) ^ m * (1 + (-2) ^ d - (1 + (-2) ^ y) * (-2) ^ (m + d)) := by
      unfold N; ring
    rw [e, neg_two_pow m]; ring

/-- (b) egyenlő szélső közök, m ≥ 2: N = 2^(m+1) · páratlan. -/
lemma N_case_b {m y : ℕ} (hm : 2 ≤ m) : ∃ u : ℤ, Odd u ∧ N m y (m + 0) = 2 ^ (m + 1) * u := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨(-1) ^ (n + 1) * (1 + (1 + (-2) ^ y) * (-2) ^ n), ?_, ?_⟩
  · apply (odd_neg_one_pow _).mul
    exact (by decide : Odd (1 : ℤ)).add_even ((even_neg_two_pow (by omega)).mul_left _)
  · have e : N (n + 1) y (n + 1 + 0) = (-2) ^ (n + 1) * 2 * (1 + (1 + (-2) ^ y) * (-2) ^ n) := by
      unfold N; ring
    rw [e, neg_two_pow (n + 1)]; ring

/-- (c) m = M = 1, y ≥ 2: N = 2^3 · páratlan. -/
lemma N_case_c {y : ℕ} (hy : 2 ≤ y) : ∃ u : ℤ, Odd u ∧ N 1 y (1 + 0) = 2 ^ 3 * u := by
  obtain ⟨w, rfl⟩ : ∃ w, y = w + 2 := ⟨y - 2, by omega⟩
  refine ⟨-1 - 2 * (-2) ^ w, ?_, ?_⟩
  · have : Even (2 * (-2 : ℤ) ^ w) := even_two_mul _
    exact (by decide : Odd (-1 : ℤ)).sub_even this
  · unfold N; ring

/-- (d) (1, 1, 1): N = 0. -/
lemma N_case_d : N 1 1 (1 + 0) = 0 := by unfold N; norm_num

/-! ### A valós oldal t = -1/2-nél: előjel és nagyság -/

lemma H_half_pos {m y d : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) : 0 < H (-1 / 2) m y d := by
  generalize ht_def : (-1 / 2 : ℝ) = t
  have ht : |t| < 1 := by rw [← ht_def]; norm_num [abs_of_neg]
  have hab : |t| = 1 / 2 := by rw [← ht_def]; norm_num [abs_of_neg]
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  have hv := abs_le.mpr (pow_bounds ht (le_refl y))
  rw [hab] at hv
  have hv1 : |t ^ y| ≤ 1 / 2 := by
    calc |t ^ y| = |t| ^ y := abs_pow _ _
      _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht.le hy
      _ = 1 / 2 := by rw [hab, pow_one]
  obtain ⟨hv2, hv3⟩ := abs_le.mp hv1
  unfold H
  apply div_pos _ hden
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hw : |t ^ (m + 0)| ≤ 1 / 2 := by
      calc |t ^ (m + 0)| = |t| ^ (m + 0) := abs_pow _ _
        _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
        _ = 1 / 2 := by rw [hab, pow_one]
    have hp : |(1 + t ^ y) * t ^ (m + 0)| ≤ 3 / 2 * (1 / 2) := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + t ^ y)]
      exact mul_le_mul (by linarith) hw (abs_nonneg _) (by norm_num)
    have := (abs_le.mp hp).2
    simp only [pow_zero]
    linarith
  · have he : |t ^ d| ≤ 1 / 2 := by
      calc |t ^ d| = |t| ^ d := abs_pow _ _
        _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht.le hd
        _ = 1 / 2 := by rw [hab, pow_one]
    have hw : |t ^ (m + d)| ≤ 1 / 4 := by
      calc |t ^ (m + d)| = |t| ^ (m + d) := abs_pow _ _
        _ ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
        _ = 1 / 4 := by rw [hab]; norm_num
    have hp : |(1 + t ^ y) * t ^ (m + d)| ≤ 3 / 2 * (1 / 4) := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + t ^ y)]
      exact mul_le_mul (by linarith) hw (abs_nonneg _) (by norm_num)
    have := (abs_le.mp hp).2
    have := (abs_le.mp he).1
    linarith

/-- m = 3 < M: H < 4. -/
lemma H_half_small {y d : ℕ} (hy : 1 ≤ y) (hd : 1 ≤ d) : H (-1 / 2) 3 y d < 4 := by
  generalize ht_def : (-1 / 2 : ℝ) = t
  have ht : |t| < 1 := by rw [← ht_def]; norm_num [abs_of_neg]
  have hab : |t| = 1 / 2 := by rw [← ht_def]; norm_num [abs_of_neg]
  have hden := pos_one_sub_pow ht (n := 3 + y + (3 + d)) (by omega)
  have hs : 1 / 2 ≤ 1 - t ^ (3 + y + (3 + d)) := by
    have : |t ^ (3 + y + (3 + d))| ≤ 1 / 2 := by
      calc |t ^ (3 + y + (3 + d))| = |t| ^ (3 + y + (3 + d)) := abs_pow _ _
        _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
        _ = 1 / 2 := by rw [hab, pow_one]
    linarith [(abs_le.mp this).2]
  have he : t ^ d ≤ 1 / 2 := by
    have : |t ^ d| ≤ 1 / 2 := by
      calc |t ^ d| = |t| ^ d := abs_pow _ _
        _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht.le hd
        _ = 1 / 2 := by rw [hab, pow_one]
    linarith [(abs_le.mp this).2]
  have hv : |t ^ y| ≤ 1 / 2 := by
    calc |t ^ y| = |t| ^ y := abs_pow _ _
      _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht.le hy
      _ = 1 / 2 := by rw [hab, pow_one]
  have hw : |t ^ (3 + d)| ≤ 1 / 8 := by
    calc |t ^ (3 + d)| = |t| ^ (3 + d) := abs_pow _ _
      _ ≤ |t| ^ 3 := pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
      _ = 1 / 8 := by rw [hab]; norm_num
  have hp : |(1 + t ^ y) * t ^ (3 + d)| ≤ 3 / 2 * (1 / 8) := by
    rw [abs_mul, abs_of_pos (by linarith [(abs_le.mp hv).1] : (0:ℝ) < 1 + t ^ y)]
    exact mul_le_mul (by linarith [(abs_le.mp hv).2]) hw (abs_nonneg _) (by norm_num)
  unfold H
  rw [div_lt_iff₀ hden]
  linarith [(abs_le.mp hp).1]

/-- m = M = 1, y ≥ 2: H > 1. -/
lemma H_half_big {y : ℕ} (hy : 2 ≤ y) : 1 < H (-1 / 2) 1 y 0 := by
  generalize ht_def : (-1 / 2 : ℝ) = t
  have ht : |t| < 1 := by rw [← ht_def]; norm_num [abs_of_neg]
  have hab : |t| = 1 / 2 := by rw [← ht_def]; norm_num [abs_of_neg]
  have hden := pos_one_sub_pow ht (n := 1 + y + (1 + 0)) (by omega)
  have hv : |t ^ y| ≤ 1 / 4 := by
    calc |t ^ y| = |t| ^ y := abs_pow _ _
      _ ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht.le hy
      _ = 1 / 4 := by rw [hab]; norm_num
  have hs : |t ^ (1 + y + (1 + 0))| ≤ 1 / 4 := by
    calc |t ^ (1 + y + (1 + 0))| = |t| ^ (1 + y + (1 + 0)) := abs_pow _ _
      _ ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega)
      _ = 1 / 4 := by rw [hab]; norm_num
  unfold H
  rw [one_lt_div hden]
  simp only [pow_zero, add_zero, pow_one] at hs ⊢
  rw [← ht_def] at hv hs ⊢
  have h1 := (abs_le.mp hv).1
  have h2 := (abs_le.mp hs).1
  have e : (1 + (-1 / 2 : ℝ) ^ y) * (-1 / 2) = -(1 / 2) - (1 / 2) * (-1 / 2 : ℝ) ^ y := by ring
  rw [e]
  linarith

/-! ### A t = -1/2 tétel -/

theorem half_injective {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K (-1 / 2) x y z = K (-1 / 2) x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have ht : |(-1 / 2 : ℝ)| < 1 := by norm_num [abs_of_neg]
  have ht0 : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  -- 1. lépés: y, a 2-es kitevőből
  have hyy : y = y' := by
    rw [K_half hx hy hz, K_half hx' hy' hz'] at h
    have g1 : (G (x + y + z) : ℝ) ≠ 0 := by exact_mod_cast G_ne (by omega)
    have g2 : (G y : ℝ) ≠ 0 := by exact_mod_cast G_ne hy
    have g3 : (G (x' + y' + z') : ℝ) ≠ 0 := by exact_mod_cast G_ne (by omega)
    have g4 : (G y' : ℝ) ≠ 0 := by exact_mod_cast G_ne hy'
    rw [div_eq_div_iff (mul_ne_zero g1 g2) (mul_ne_zero g3 g4)] at h
    have hZ0 : G (x + y) * G (y + z) * (G (x' + y' + z') * G y')
        = G (x' + y') * G (y' + z') * (G (x + y + z) * G y) := by exact_mod_cast h
    rw [G_identity x y z, G_identity x' y' z'] at hZ0
    have e : (-2) ^ y * (G x * G z * G (x' + y' + z') * G y')
        = (-2) ^ y' * (G x' * G z' * G (x + y + z) * G y) := by linear_combination hZ0
    rw [neg_two_pow, neg_two_pow] at e
    have o1 : Odd ((-1) ^ y * (G x * G z * G (x' + y' + z') * G y')) :=
      (odd_neg_one_pow y).mul ((((G_odd hx).mul (G_odd hz)).mul (G_odd (by omega))).mul (G_odd hy'))
    have o2 : Odd ((-1) ^ y' * (G x' * G z' * G (x + y + z) * G y)) :=
      (odd_neg_one_pow y').mul ((((G_odd hx').mul (G_odd hz')).mul (G_odd (by omega))).mul (G_odd hy))
    exact two_pow_eq o1 o2 (by linear_combination e)
  subst hyy
  -- 2. lépés: a kisebb szélső köz
  have hC := C_eq_of_K_eq ht ht0 hx hy hz hx' hz' h
  rw [C_minmax _ x y z, C_minmax _ x' y z'] at hC
  have hm1 : 1 ≤ min x z := le_min hx hz
  have hm1' : 1 ≤ min x' z' := le_min hx' hz'
  have hmm : min x z = min x' z' := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (min_le_max : min x z ≤ max x z)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (min_le_max : min x' z' ≤ max x' z')
    generalize hmdef : min x z = m at *
    generalize hmdef' : min x' z' = m' at *
    rw [hd, hd'] at hC
    -- valós oldal: B = t^m H, H > 0
    have hB : 1 - C (-1 / 2) m y (m + d) = 1 - C (-1 / 2) m' y (m' + d') := by rw [hC]
    rw [B_eq ht hm1, B_eq ht hm1'] at hB
    have hH := H_half_pos (d := d) hm1 hy
    have hH' := H_half_pos (d := d') hm1' hy
    -- paritás az előjelből
    have hpar : (Even m ↔ Even m') := by
      have hneg : (-1 / 2 : ℝ) < 0 := by norm_num
      constructor
      · intro he
        by_contra hne
        have ho := Nat.not_even_iff_odd.mp hne
        have a := mul_pos (he.pow_pos ht0) hH
        have b := mul_neg_of_neg_of_pos (ho.pow_neg hneg) hH'
        linarith
      · intro he
        by_contra hne
        have ho := Nat.not_even_iff_odd.mp hne
        have a := mul_pos (he.pow_pos ht0) hH'
        have b := mul_neg_of_neg_of_pos (ho.pow_neg hneg) hH
        linarith
    -- egész oldal: N·G(S') = N'·G(S)
    rw [C_half hy, C_half hy] at hC
    have g1 : (G (m + y + (m + d)) : ℝ) ≠ 0 := by exact_mod_cast G_ne (by omega)
    have g2 : (G (m' + y + (m' + d')) : ℝ) ≠ 0 := by exact_mod_cast G_ne (by omega)
    rw [div_eq_div_iff g1 g2] at hC
    have hCi : -3 * (-2) ^ y * (G m * G (m + d)) * G (m' + y + (m' + d'))
        = -3 * (-2) ^ y * (G m' * G (m' + d')) * G (m + y + (m + d)) := by exact_mod_cast hC
    have hq : (-3 * (-2 : ℤ) ^ y) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    have hZ : G m * G (m + d) * G (m' + y + (m' + d'))
        = G m' * G (m' + d') * G (m + y + (m + d)) := by
      apply mul_left_cancel₀ hq
      linear_combination hCi
    have hN : N m y (m + d) * G (m' + y + (m' + d')) = N m' y (m' + d') * G (m + y + (m + d)) := by
      rw [N_eq, N_eq]; linear_combination (-9 : ℤ) * hZ
    have oS : Odd (G (m + y + (m + d))) := G_odd (by omega)
    have oS' : Odd (G (m' + y + (m' + d'))) := G_odd (by omega)
    -- az osztályozás
    have cls : ∀ (k : ℕ) (dd : ℕ), 1 ≤ k →
        (N k y (k + dd) = 0 ∧ k = 1 ∧ dd = 0 ∧ y = 1) ∨
        (∃ u, Odd u ∧ N k y (k + dd) = 2 ^ k * u ∧ 1 ≤ dd) ∨
        (∃ u, Odd u ∧ N k y (k + dd) = 2 ^ (k + 1) * u ∧ dd = 0 ∧ 2 ≤ k) ∨
        (∃ u, Odd u ∧ N k y (k + dd) = 2 ^ 3 * u ∧ dd = 0 ∧ k = 1 ∧ 2 ≤ y) := by
      intro k dd hk
      rcases Nat.eq_zero_or_pos dd with h0 | h0
      · subst h0
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · have hk1 : k = 1 := by omega
          subst hk1
          rcases Nat.lt_or_ge y 2 with hy2 | hy2
          · have : y = 1 := by omega
            subst this
            exact Or.inl ⟨N_case_d, rfl, rfl, rfl⟩
          · obtain ⟨u, hu, he⟩ := N_case_c hy2
            exact Or.inr (Or.inr (Or.inr ⟨u, hu, he, rfl, rfl, hy2⟩))
        · obtain ⟨u, hu, he⟩ := N_case_b (y := y) hk2
          exact Or.inr (Or.inr (Or.inl ⟨u, hu, he, rfl, hk2⟩))
      · obtain ⟨u, hu, he⟩ := N_case_a (m := k) (y := y) h0
        exact Or.inr (Or.inl ⟨u, hu, he, h0⟩)
    have hGS : G (m + y + (m + d)) ≠ 0 := G_ne (by omega)
    have hGS' : G (m' + y + (m' + d')) ≠ 0 := G_ne (by omega)
    -- B-k egyenlősége a nagyság-esethez
    have big_small : ∀ {dA : ℕ}, 1 ≤ dA →
        (-1 / 2 : ℝ) ^ 3 * H (-1 / 2) 3 y dA = (-1 / 2) ^ 1 * H (-1 / 2) 1 y 0 → 2 ≤ y → False := by
      intro dA hdA he hy2
      have a := H_half_small hy hdA
      have b := H_half_big hy2
      norm_num at he
      linarith
    rcases cls m d hm1 with ⟨hN0, hk1, hd0, hy1⟩ | ⟨u, hu, hNu, hd1⟩ | ⟨u, hu, hNu, hd0, hk2⟩ |
        ⟨u, hu, hNu, hd0, hk1, hy2⟩ <;>
      rcases cls m' d' hm1' with ⟨hN0', hk1', hd0', hy1'⟩ | ⟨u', hu', hNu', hd1'⟩ |
        ⟨u', hu', hNu', hd0', hk2'⟩ | ⟨u', hu', hNu', hd0', hk1', hy2'⟩
    -- 16 eset
    · omega
    · exfalso; rw [hN0, hNu'] at hN; exact zero_ne hu' hGS hN
    · exfalso; rw [hN0, hNu'] at hN; exact zero_ne hu' hGS hN
    · exfalso; rw [hN0, hNu'] at hN; exact zero_ne hu' hGS hN
    · exfalso; rw [hN0', hNu] at hN; exact zero_ne hu hGS' hN.symm
    · rw [hNu, hNu'] at hN
      exact two_pow_eq (a := m) (b := m') (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
    · exfalso
      rw [hNu, hNu'] at hN
      have := two_pow_eq (a := m) (b := m' + 1) (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      have : Even m ↔ Even m' := hpar
      rw [show m = m' + 1 by omega] at this
      rw [Nat.even_add_one] at this; tauto
    · rw [hNu, hNu'] at hN
      have hk := two_pow_eq (a := m) (b := 3) (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      -- m = 3, d ≥ 1 és m' = 1, d' = 0, y ≥ 2: nagyság
      exfalso
      have hm3 : m = 3 := by omega
      have e1 : m' = 1 := hk1'
      rw [hm3, e1, hd0'] at hB
      exact big_small hd1 hB hy2'
    · exfalso; rw [hN0', hNu] at hN; exact zero_ne hu hGS' hN.symm
    · exfalso
      rw [hNu, hNu'] at hN
      have := two_pow_eq (a := m + 1) (b := m') (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      have : Even m ↔ Even m' := hpar
      rw [show m' = m + 1 by omega] at this
      rw [Nat.even_add_one] at this; tauto
    · rw [hNu, hNu'] at hN
      have := two_pow_eq (a := m + 1) (b := m' + 1) (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      omega
    · exfalso
      rw [hNu, hNu'] at hN
      have := two_pow_eq (a := m + 1) (b := 3) (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      have : Even m ↔ Even m' := hpar
      rw [show m = 2 by omega, show m' = 1 by omega] at this
      exact absurd this (by decide)
    · exfalso; rw [hN0', hNu] at hN; exact zero_ne hu hGS' hN.symm
    · rw [hNu, hNu'] at hN
      have hk := two_pow_eq (a := 3) (b := m') (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      exfalso
      have hm3 : m' = 3 := by omega
      rw [hm3, hk1, hd0] at hB
      exact big_small hd1' hB.symm hy2
    · exfalso
      rw [hNu, hNu'] at hN
      have := two_pow_eq (a := 3) (b := m' + 1) (hu.mul oS') (hu'.mul oS) (by linear_combination hN)
      have : Even m ↔ Even m' := hpar
      rw [show m = 1 by omega, show m' = 2 by omega] at this
      exact absurd this (by decide)
    · omega
  rw [← hmm] at hC
  have hMM := C_inj_right ht ht0 hm1 hy hC
  refine ⟨rfl, ?_⟩
  omega

end KettosviszonyAblak
