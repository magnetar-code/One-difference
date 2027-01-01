import Mathlib

/-!
# Fémes megfordítás: az éles 1-es küszöb minden a ≥ 2-re

Szabály: x(n+2) = a·x(n+1) + x(n), a ≥ 2 egész (a = 2: Pell). r = 1/β = (√(a²+4) − a)/2, r² + a·r = 1.
Mérőszám: e_n = (a+1)·x_n − x_(n+1) − r²·(x_(n+2) − x_(n+1)).

Előzetes rögzítés: 2026-12-22 (`2026-12-22_Femes_megforditas_elozetes_rogzites.md`).
A küszöb és az ellenpélda: Opus (2026-12-22). A teljes kézi bizonyítás, a Pell-határesettel: Dotti (2026-12-23).
A formalizálás és az a − 1 ≥ 1 alakú egyszerűsítés: Opus (2026-12-23).
-/

namespace FemesInverz

open Filter

variable (a : ℕ) (x : ℕ → ℤ)

noncomputable def r : ℝ := (Real.sqrt ((a:ℝ) ^ 2 + 4) - a) / 2

lemma r_eq : r a ^ 2 + a * r a = 1 := by
  have h : Real.sqrt ((a:ℝ) ^ 2 + 4) ^ 2 = (a:ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  unfold r; linear_combination h / 4

lemma r_pos : 0 < r a := by
  have h : (a:ℝ) < Real.sqrt ((a:ℝ) ^ 2 + 4) := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  unfold r; linarith

lemma r_lt_half {a : ℕ} (ha : 2 ≤ a) : r a < 1 / 2 := by
  have h := r_eq a; have h0 := r_pos a
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  by_contra hc
  push Not at hc
  nlinarith

lemma r_irr {a : ℕ} (ha : 2 ≤ a) : Irrational (r a) := by
  have h := r_eq a; have h0 := r_pos a; have h1 := r_lt_half ha
  have hw : Irrational (2 * r a + a) := by
    refine irrational_nrt_of_notint_nrt 2 ((a:ℤ) ^ 2 + 4) ?_ ?_ (by norm_num)
    · push_cast; linear_combination 4 * h
    · rintro ⟨z, hz⟩
      have h2 : (a:ℝ) < z := by linarith
      have h3 : (z:ℝ) < a + 1 := by linarith
      have h4 : (a:ℤ) < z := by exact_mod_cast h2
      have h5 : z < (a:ℤ) + 1 := by exact_mod_cast h3
      omega
  rintro ⟨q, hq⟩
  exact hw ⟨2 * q + a, by push_cast; rw [hq]⟩

/-- A szabály hibája. -/
def D (n : ℕ) : ℤ := x (n+2) - a * x (n+1) - x n
noncomputable def y (n : ℕ) : ℝ := (x (n+1) : ℝ) - (a + r a) * x n
noncomputable def u (n : ℕ) : ℝ := (1 + r a) * y a x n
/-- Az eltérés, egész beosztásban. -/
noncomputable def e (n : ℕ) : ℝ :=
  (a + 1) * (x n : ℝ) - x (n+1) - r a ^ 2 * ((x (n+2) : ℝ) - x (n+1))

lemma D_eq (n : ℕ) : (D a x n : ℝ) = y a x (n+1) + r a * y a x n := by
  unfold D y; push_cast; linear_combination (x n : ℝ) * r_eq a

lemma e_eq_y (n : ℕ) :
    e a x n = -(1 + r a - r a ^ 2) * y a x n - r a ^ 2 * y a x (n+1) := by
  unfold e y; linear_combination (-(x n : ℝ) - r a * x (n+1) + r a * x n) * r_eq a

lemma e_eq_u (n : ℕ) : e a x n = -(a * r a * u a x n + r a ^ 2 * D a x n) := by
  have h1 := e_eq_y a x n; have h2 := D_eq a x n
  unfold u; rw [h1, h2]; linear_combination (1 + r a) * y a x n * r_eq a

lemma u_succ (n : ℕ) : u a x (n+1) = (1 + r a) * D a x n - r a * u a x n := by
  have h2 := D_eq a x n
  unfold u; rw [h2]; ring

lemma u_int (n : ℕ) :
    u a x n = ((x (n+1) - (a+1) * x n : ℤ) : ℝ) + ((x (n+1) - x n : ℤ) : ℝ) * r a := by
  unfold u y; push_cast; linear_combination (-(x n : ℝ)) * r_eq a

/-- p + q·r = 0 egész p, q mellett csak q = 0-ra lehet. -/
lemma irr_zero {a : ℕ} (ha : 2 ≤ a) {p q : ℤ} (h : (p:ℝ) + q * r a = 0) : q = 0 := by
  by_contra hq
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  refine r_irr ha ⟨(-p : ℤ) / (q : ℤ), ?_⟩
  push_cast; rw [div_eq_iff hq']; linarith

section fo
variable {a x}

/-- u ≠ ±1, ha x_n < x_(n+1). -/
lemma u_ne_one (ha : 2 ≤ a) {n : ℕ} (hx : x n < x (n+1)) {s : ℤ} : u a x n ≠ s := by
  intro h
  rw [u_int] at h
  have := irr_zero ha (p := x (n+1) - (a+1) * x n - s) (q := x (n+1) - x n)
    (by push_cast at h ⊢; linarith)
  omega

/-- a·u ≠ ±(a + r). -/
lemma u_ne_A (ha : 2 ≤ a) {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (a:ℝ) * u a x n ≠ s * (a + r a) := by
  intro h
  rw [u_int] at h
  have h1 := irr_zero ha (p := a * (x (n+1) - (a+1) * x n) - s * a)
    (q := a * (x (n+1) - x n) - s) (by push_cast at h ⊢; linarith)
  have hdvd : (a:ℤ) ∣ s := ⟨x (n+1) - x n, by linarith⟩
  have h2 : (a:ℤ) ∣ 1 := by rcases hs with rfl | rfl; exacts [hdvd, (dvd_neg.mp hdvd)]
  have := Int.le_of_dvd one_pos h2
  omega

/-- A visszafelé iterálás: |y_n| < 1 a teljes tartományban. -/
lemma y_lt_one (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) : ∀ n ≥ N0, |y a x n| < 1 := by
  have hr := r_eq a; have r0 := r_pos a; have r1 := r_lt_half ha
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  generalize hrr : r a = R at *
  -- növekedés
  have hgrow : ∀ n ≥ N0, (x (n+1) : ℝ) ≤ (a+1) * x n + 1 := by
    intro n hn
    have h1 := (abs_le.mp (he n hn)).1
    have h2 : (x (n+1) : ℝ) < x (n+2) := by exact_mod_cast hinc (n+1) (by omega)
    unfold e at h1; rw [hrr] at h1
    nlinarith [mul_pos (pow_pos r0 2) (sub_pos.mpr h2)]
  have hpos : ∀ n ≥ N0, (0:ℝ) ≤ x n := by
    intro n hn
    have h1 : (x n : ℝ) < x (n+1) := by exact_mod_cast hinc n hn
    have h2 := hgrow n hn
    have h3 : (-1:ℝ) < x n := by nlinarith
    have h4 : (-1:ℤ) < x n := by exact_mod_cast h3
    have h5 : (0:ℤ) ≤ x n := by omega
    exact_mod_cast h5
  have hbound : ∀ i, (x (N0 + i) : ℝ) + 1 ≤ (a+1) ^ i * (x N0 + 1) := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      have h2 := hgrow (N0 + i) (by omega)
      have hs : N0 + (i+1) = N0 + i + 1 := by ring
      rw [hs, pow_succ]
      have := mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ a + 1)
      nlinarith
  have hyb : ∀ i, |y a x (N0 + i)| ≤ a * ((a+1) ^ i * (x N0 + 1)) := by
    intro i
    have h1 := hbound i; have h2 := hgrow (N0 + i) (by omega); have h3 := hpos (N0 + i) (by omega)
    have h4 : (x (N0+i) : ℝ) < x (N0+i+1) := by exact_mod_cast hinc (N0+i) (by omega)
    have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ a)
    unfold y; rw [hrr, abs_le]
    constructor <;> nlinarith [mul_nonneg r0.le h3]
  -- összehúzás
  have hC : 0 < 1 + R - R ^ 2 := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = R ^ 2 / (1 + R - R ^ 2) := ⟨_, rfl⟩
  have hqC : q * (1 + R - R ^ 2) = R ^ 2 := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = 1 / (1 + R - 2 * R ^ 2) := ⟨_, rfl⟩
  have hden : 1 < 1 + R - 2 * R ^ 2 := by nlinarith
  have hBC : B * (1 + R - 2 * R ^ 2) = 1 := by
    rw [hB]; exact div_mul_cancel₀ 1 (by linarith)
  have hB0 : 0 < B := by rw [hB]; positivity
  have hB1 : B < 1 := by nlinarith
  have hstep : ∀ n ≥ N0, |y a x n| - B ≤ q * (|y a x (n+1)| - B) := by
    intro n hn
    have h1 := he n hn
    rw [e_eq_y, hrr] at h1
    have h2 : (1 + R - R ^ 2) * |y a x n| ≤ 1 + R ^ 2 * |y a x (n+1)| := by
      have h3 : (1 + R - R ^ 2) * y a x n =
          -(-(1 + R - R ^ 2) * y a x n - R ^ 2 * y a x (n+1)) + -(R ^ 2 * y a x (n+1)) := by ring
      calc (1 + R - R ^ 2) * |y a x n| = |(1 + R - R ^ 2) * y a x n| := by
            rw [abs_mul, abs_of_pos hC]
        _ ≤ |-(-(1 + R - R ^ 2) * y a x n - R ^ 2 * y a x (n+1))| + |-(R ^ 2 * y a x (n+1))| := by
            conv_lhs => rw [h3]
            exact abs_add_le _ _
        _ ≤ 1 + R ^ 2 * |y a x (n+1)| := by
            rw [abs_neg, abs_neg, abs_mul (R^2), abs_of_nonneg (sq_nonneg R)]; linarith
    have key : (1 + R - R ^ 2) * (|y a x n| - B) ≤
        (1 + R - R ^ 2) * (q * (|y a x (n+1)| - B)) := by
      have : (1 + R - R ^ 2) * (q * (|y a x (n+1)| - B)) = R ^ 2 * (|y a x (n+1)| - B) := by
        linear_combination (|y a x (n+1)| - B) * hqC
      rw [this]; linarith
    exact le_of_mul_le_mul_left key hC
  have hiter : ∀ k : ℕ, ∀ n ≥ N0, |y a x n| - B ≤ q ^ k * (|y a x (n+k)| - B) := by
    intro k; induction k with
    | zero => intro n hn; simp
    | succ k ih =>
      intro n hn
      have h2 := hstep (n + k) (by omega)
      calc |y a x n| - B ≤ q ^ k * (|y a x (n+k)| - B) := ih n hn
        _ ≤ q ^ k * (q * (|y a x (n+k+1)| - B)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0 k)
        _ = q ^ (k+1) * (|y a x (n+(k+1))| - B) := by rw [← add_assoc, pow_succ]; ring
  have hqa0 : 0 ≤ q * (a+1) := by positivity
  have hqa1 : q * (a+1) < 1 := by
    have h1 : R ^ 2 * (a+1) < 1 + R - R ^ 2 := by
      have : R ^ 2 * (a+1) = R - R ^ 3 + R ^ 2 := by linear_combination R * hr
      rw [this]; nlinarith [pow_pos r0 3]
    have h2 : q * (a+1) * (1 + R - R ^ 2) = R ^ 2 * (a+1) := by
      linear_combination ((a:ℝ)+1) * hqC
    by_contra hc
    push Not at hc
    nlinarith
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = N0 + i := ⟨n - N0, by omega⟩
  have hlim : Tendsto (fun k : ℕ => a * ((a+1) ^ i * ((x N0 : ℝ) + 1)) * (q * (a+1)) ^ k) atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqa0 hqa1).const_mul
      (a * (((a:ℝ)+1) ^ i * ((x N0 : ℝ) + 1)))
  have hle : ∀ k : ℕ, |y a x (N0+i)| - B ≤
      a * ((a+1) ^ i * ((x N0 : ℝ) + 1)) * (q * (a+1)) ^ k := by
    intro k
    have h1 := hiter k (N0+i) (by omega)
    have h2 := hyb (i+k)
    rw [← add_assoc] at h2
    have hqk := pow_nonneg hq0 k
    calc |y a x (N0+i)| - B ≤ q ^ k * (|y a x (N0+i+k)| - B) := h1
      _ ≤ q ^ k * |y a x (N0+i+k)| := by nlinarith
      _ ≤ q ^ k * (a * ((a+1) ^ (i+k) * (x N0 + 1))) := mul_le_mul_of_nonneg_left h2 hqk
      _ = _ := by rw [pow_add, mul_pow]; ring
  have := ge_of_tendsto' hlim hle
  linarith

/-- A hiba csak −1, 0 vagy 1 lehet. -/
lemma D_three (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) : ∀ n ≥ N0, D a x n = 0 ∨ D a x n = 1 ∨ D a x n = -1 := by
  intro n hn
  have r0 := r_pos a; have r1 := r_lt_half ha
  have h1 := y_lt_one ha N0 hinc he n hn
  have h2 := y_lt_one ha N0 hinc he (n+1) (by omega)
  have h := D_eq a x n
  rw [abs_lt] at h1 h2
  have h3 : (D a x n : ℝ) < 2 := by nlinarith
  have h4 : (-2:ℝ) < D a x n := by nlinarith
  have h5 : D a x n < 2 := by exact_mod_cast h3
  have h6 : -2 < D a x n := by exact_mod_cast h4
  omega

/-- Megengedett lépés d = 0-val: a·|u| ≤ a + r. -/
lemma state_zero {n : ℕ} (he : |e a x n| ≤ 1) (hD : D a x n = 0) :
    (a:ℝ) * |u a x n| ≤ a + r a := by
  have r0 := r_pos a; have hr := r_eq a
  rw [e_eq_u, hD, abs_neg] at he
  have h1 : |(a:ℝ) * r a * u a x n + r a ^ 2 * ((0:ℤ):ℝ)| = r a * (a * |u a x n|) := by
    push_cast; rw [mul_zero, add_zero, abs_mul, abs_of_nonneg (by positivity)]; ring
  rw [h1] at he
  have h2 : r a * (a * |u a x n|) ≤ r a * (a + r a) := by nlinarith
  exact le_of_mul_le_mul_left h2 r0

/-- Megengedett lépés d = s = ±1-gyel: s·u ≤ 1 és a·s·u ≥ −(a + 2r). -/
lemma state_one (ha : 2 ≤ a) {n : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (he : |e a x n| ≤ 1)
    (hD : D a x n = s) : (s:ℝ) * u a x n ≤ 1 ∧ -((a:ℝ) + 2 * r a) ≤ a * (s * u a x n) := by
  have r0 := r_pos a; have hr := r_eq a
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  have har : 0 < (a:ℝ) * r a := by positivity
  rw [e_eq_u, hD, abs_neg, abs_le] at he
  have hu : (a:ℝ) * r a * (s * u a x n) ≤ a * r a * 1 ∧
      r a * (-((a:ℝ) + 2 * r a)) ≤ r a * (a * (s * u a x n)) := by
    rcases hs with rfl | rfl <;> push_cast at he ⊢ <;> constructor <;> nlinarith
  exact ⟨le_of_mul_le_mul_left hu.1 har, le_of_mul_le_mul_left hu.2 r0⟩

/-- Minden megengedett állapotban |u| ≤ 1 + r (itt kell a ≥ 2). -/
lemma state_bound (ha : 2 ≤ a) {n : ℕ} (he : |e a x n| ≤ 1)
    (hD : D a x n = 0 ∨ D a x n = 1 ∨ D a x n = -1) : |u a x n| ≤ 1 + r a := by
  have r0 := r_pos a
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hA0 : (0:ℝ) < a := by linarith
  suffices h : (a:ℝ) * |u a x n| ≤ a * (1 + r a) from le_of_mul_le_mul_left h hA0
  rcases hD with h | h | h
  · have := state_zero he h; nlinarith
  · obtain ⟨h1, h2⟩ := state_one ha (Or.inl rfl) he h
    push_cast at h1 h2
    rcases abs_cases (u a x n) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> nlinarith
  · obtain ⟨h1, h2⟩ := state_one ha (Or.inr rfl) he h
    push_cast at h1 h2
    rcases abs_cases (u a x n) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> nlinarith

/-- |u| > 1 után nem jöhet azonnal sértés. -/
lemma no_dev (ha : 2 ≤ a) {n : ℕ} (he : |e a x n| ≤ 1) (he' : |e a x (n+1)| ≤ 1)
    (hD' : D a x (n+1) = 0 ∨ D a x (n+1) = 1 ∨ D a x (n+1) = -1)
    (hu : 1 < |u a x n|) {s : ℤ} (hs : s = 1 ∨ s = -1) : D a x n ≠ s := by
  intro hD
  have r0 := r_pos a
  have h1 := (state_one ha hs he hD).1
  have h2 := state_bound ha he' hD'
  rw [u_succ, hD] at h2
  rw [abs_le] at h2
  rcases hs with rfl | rfl <;> push_cast at h1 h2 <;>
    rcases abs_cases (u a x n) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] at hu <;> nlinarith

/-- **Fémes megfordítás, éles küszöb.** Legyen a ≥ 2 egész. Ha egy egész sorozat N0-tól szigorúan nő, és
N0-tól minden n-re |e_n| ≤ 1, akkor a teljes n ≥ N0 tartományban legfeljebb egy olyan index van, ahol
x(n+2) = a·x(n+1) + x(n) nem teljesül. -/
theorem legfeljebb_egy_sertes (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) :
    ∀ m ≥ N0, D a x m ≠ 0 → ∀ n > m, D a x n = 0 := by
  have r0 := r_pos a; have hr := r_eq a; have r1 := r_lt_half ha
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hA0 : (0:ℝ) < a := by linarith
  have hD3 := D_three ha N0 hinc he
  intro m hm hDm
  -- sértés után |u| > 1
  have hafter : 1 < |u a x (m+1)| := by
    obtain ⟨s, hs, hDs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ D a x m = s := by
      rcases hD3 m hm with h | h | h
      · exact absurd h hDm
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨-1, Or.inr rfl, h⟩
    have h1 := (state_one ha hs (he m hm) hDs).1
    have h2 := u_succ a x m
    rw [hDs] at h2
    have hge : 1 ≤ (s:ℝ) * u a x (m+1) := by
      rw [h2]; rcases hs with rfl | rfl <;> push_cast at h1 ⊢ <;> nlinarith
    have hne := u_ne_one ha (hinc (m+1) (by omega)) (s := s)
    rcases hs with rfl | rfl
    · push_cast at hge hne
      exact lt_of_lt_of_le (lt_of_le_of_ne (by linarith) (Ne.symm hne)) (le_abs_self _)
    · push_cast at hge hne
      have : 1 < -u a x (m+1) := lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
      exact lt_of_lt_of_le this (neg_le_abs _)
  -- az első lépés nulla, ezért a·|u| < a + r szigorúan
  have hz1 : D a x (m+1) = 0 := by
    rcases hD3 (m+1) (by omega) with h | h | h
    · exact h
    · exact absurd h (no_dev ha (he _ (by omega)) (he _ (by omega)) (hD3 _ (by omega)) hafter
        (Or.inl rfl))
    · exact absurd h (no_dev ha (he _ (by omega)) (he _ (by omega)) (hD3 _ (by omega)) hafter
        (Or.inr rfl))
  have hlt : (a:ℝ) * |u a x (m+1)| < a + r a := by
    refine lt_of_le_of_ne (state_zero (he _ (by omega)) hz1) ?_
    intro h
    rcases abs_cases (u a x (m+1)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] at h
    · exact u_ne_A ha (x := x) (n := m+1) (Or.inl rfl) (by push_cast; linarith)
    · exact u_ne_A ha (x := x) (n := m+1) (Or.inr rfl) (by push_cast; linarith)
  -- indukció: minden további lépés nulla, és |u| nem nő
  have hind : ∀ k : ℕ, D a x (m+1+k) = 0 ∧ |u a x (m+1+k+1)| ≤ r a * |u a x (m+1)| := by
    intro k; induction k with
    | zero =>
      refine ⟨hz1, ?_⟩
      have h := u_succ a x (m+1)
      rw [hz1] at h; push_cast at h
      rw [add_zero, h, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos r0]
    | succ k ih =>
      obtain ⟨_, ihu⟩ := ih
      set n := m+1+k+1 with hn
      have hnN : n ≥ N0 := by omega
      have hz : D a x n = 0 := by
        by_contra hne
        obtain ⟨s, hs, hDs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ D a x n = s := by
          rcases hD3 n hnN with h | h | h
          · exact absurd h hne
          · exact ⟨1, Or.inl rfl, h⟩
          · exact ⟨-1, Or.inr rfl, h⟩
        -- a sértés utáni állapot: a·|u'| > a + r; itt használjuk, hogy a − 1 ≥ 1
        have hbig : (a:ℝ) + r a < a * |u a x (n+1)| := by
          have h1 : 1 + r a - r a * |u a x n| ≤ |u a x (n+1)| := by
            rw [u_succ a x n, hDs]
            have habs := abs_le.mp (le_refl |u a x n|)
            rcases hs with rfl | rfl <;> push_cast
            · exact le_trans (by nlinarith) (le_abs_self _)
            · exact le_trans (by nlinarith) (neg_le_abs _)
          have h2 : r a * |u a x n| ≤ r a ^ 2 * |u a x (m+1)| := by
            have := mul_le_mul_of_nonneg_left ihu r0.le
            calc _ ≤ _ := this
              _ = _ := by ring
          have h3 : r a ^ 2 * (a * |u a x (m+1)|) < r a ^ 2 * (a + r a) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have h4 : r a ^ 2 * ((a:ℝ) + r a) = r a := by linear_combination r a * hr
          have h5 := mul_le_mul_of_nonneg_left h1 hA0.le
          have h6 := mul_le_mul_of_nonneg_left h2 hA0.le
          have h7 : (0:ℝ) ≤ (a - 2) * r a := mul_nonneg (by linarith) r0.le
          nlinarith
        have hgt1 : 1 < |u a x (n+1)| := by
          by_contra hc
          push Not at hc
          have := mul_le_mul_of_nonneg_left hc hA0.le
          linarith
        rcases hD3 (n+1) (by omega) with h | h | h
        · have := state_zero (he (n+1) (by omega)) h; linarith
        · exact no_dev ha (he _ (by omega)) (he _ (by omega)) (hD3 _ (by omega)) hgt1 (Or.inl rfl) h
        · exact no_dev ha (he _ (by omega)) (he _ (by omega)) (hD3 _ (by omega)) hgt1 (Or.inr rfl) h
      refine ⟨hz, ?_⟩
      have h := u_succ a x n
      rw [hz] at h; push_cast at h
      have h' : |u a x (n+1)| = r a * |u a x n| := by
        rw [h, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos r0]
      have hnn := abs_nonneg (u a x (m+1))
      calc |u a x (n+1)| = r a * |u a x n| := h'
        _ ≤ r a * (r a * |u a x (m+1)|) := mul_le_mul_of_nonneg_left ihu r0.le
        _ ≤ r a * |u a x (m+1)| := by nlinarith [mul_nonneg r0.le hnn]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = m+1+k := ⟨n - (m+1), by omega⟩
  exact (hind k).1

/-- A megfordítás: egy indextől a szabály teljesül. -/
theorem femes_inverz (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) : ∃ N, ∀ n ≥ N, x (n+2) = a * x (n+1) + x n := by
  by_cases h : ∃ m ≥ N0, D a x m ≠ 0
  · obtain ⟨m, hm, hD⟩ := h
    refine ⟨m+1, fun n hn => ?_⟩
    have := legfeljebb_egy_sertes ha N0 hinc he m hm hD n (by omega)
    unfold D at this; linarith
  · push Not at h
    exact ⟨N0, fun n hn => by have := h n hn; unfold D at this; linarith⟩

/-- Az előre irány: ha egy indextől a szabály teljesül, akkor e_n → 0. -/
theorem elore (ha : 2 ≤ a) (N : ℕ) (h : ∀ n ≥ N, x (n+2) = a * x (n+1) + x n) :
    Tendsto (e a x) atTop (nhds 0) := by
  have r0 := r_pos a; have r1 := r_lt_half ha
  have hD : ∀ n ≥ N, D a x n = 0 := fun n hn => by unfold D; rw [h n hn]; ring
  have hu : ∀ k, u a x (N+k) = (-(r a)) ^ k * u a x N := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, u_succ, hD (N+k) (by omega), ih, pow_succ]; push_cast; ring
  rw [← tendsto_add_atTop_iff_nat N]
  have hlim : Tendsto (fun k : ℕ => (-(r a)) ^ k * (-(a * r a * u a x N))) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_neg, abs_of_pos r0]; linarith : |(-(r a))| < 1)).mul_const (-(a * r a * u a x N))
  refine hlim.congr (fun k => ?_)
  rw [add_comm k N, e_eq_u, hD (N+k) (by omega), hu k]; push_cast; ring

/-- Jellemzés: egy indextől növekvő egész sorozat pontosan akkor követi egy indextől a szabályt, ha egy
indextől |e_n| ≤ 1. -/
theorem jellemzes (ha : 2 ≤ a) (hinc : ∃ N0, ∀ n ≥ N0, x n < x (n+1)) :
    (∃ N, ∀ n ≥ N, x (n+2) = a * x (n+1) + x n) ↔ ∃ N, ∀ n ≥ N, |e a x n| ≤ 1 := by
  constructor
  · rintro ⟨N, h⟩
    have h1 := (elore ha N h).abs
    rw [abs_zero] at h1
    have h2 := h1.eventually (Iio_mem_nhds one_pos)
    obtain ⟨K, hK⟩ := eventually_atTop.mp h2
    exact ⟨K, fun n hn => (hK n hn).le⟩
  · rintro ⟨N, h⟩
    obtain ⟨N0, h0⟩ := hinc
    exact femes_inverz ha (max N N0) (fun n hn => h0 n (le_trans (le_max_right _ _) hn))
      (fun n hn => h n (le_trans (le_max_left _ _) hn))

end fo

/-! ## Élesség -/

/-- Az állandó hibájú sorozat: minden lépésben eggyel kevesebb a szabálynál. -/
def pelda : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (n+2) => a * pelda (n+1) + pelda n - 1

lemma pelda_D (n : ℕ) : D a (pelda a) n = -1 := by
  unfold D; rw [pelda]; ring

lemma pelda_mono {a : ℕ} (ha : 2 ≤ a) : ∀ n, 1 ≤ pelda a n ∧ pelda a n < pelda a (n+1) := by
  have hA : (2:ℤ) ≤ a := by exact_mod_cast ha
  intro n; induction n with
  | zero => simp [pelda]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by omega, ?_⟩
    have h3 : pelda a (n+1+1) = a * pelda a (n+1) + pelda a n - 1 := by rw [pelda]
    rw [h3]; nlinarith

/-- Az állandó hibájú sorozat eltérése 1-hez tart. -/
theorem pelda_e {a : ℕ} (ha : 2 ≤ a) : Tendsto (e a (pelda a)) atTop (nhds 1) := by
  have r0 := r_pos a; have r1 := r_lt_half ha; have hr := r_eq a
  have hu : ∀ k, u a (pelda a) k = -1 + (-(r a)) ^ k * (u a (pelda a) 0 + 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [u_succ, pelda_D, ih, pow_succ]; push_cast; ring
  have hlim : Tendsto (fun k : ℕ => 1 + (-(r a)) ^ k * (-(a * r a * (u a (pelda a) 0 + 1)))) atTop
      (nhds (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_neg, abs_of_pos r0]; linarith : |(-(r a))| < 1)).mul_const
        (-(a * r a * (u a (pelda a) 0 + 1)))
  rw [add_zero] at hlim
  refine hlim.congr (fun k => ?_)
  rw [e_eq_u, pelda_D, hu k]; push_cast; linear_combination (-1 : ℝ) * hr

/-- **Élesség.** Minden a ≥ 2-höz van szigorúan növő egész sorozat, amely minden lépésben megsérti a
szabályt, mégis minden M > 1-re egy indextől |e_n| ≤ M. Tehát 1-nél nagyobb küszöb nem elég, és a
limsup |e_n| ≤ 1 feltétel sem elég. -/
theorem eles {a : ℕ} (ha : 2 ≤ a) : ∃ x : ℕ → ℤ, (∀ n, x n < x (n+1)) ∧
    (∀ n, x (n+2) ≠ a * x (n+1) + x n) ∧ (∀ M > (1:ℝ), ∃ N, ∀ n ≥ N, |e a x n| ≤ M) := by
  refine ⟨pelda a, fun n => (pelda_mono ha n).2, fun n h => ?_, fun M hM => ?_⟩
  · have := pelda_D a n; unfold D at this; omega
  · have h1 := (pelda_e ha).abs
    rw [abs_one] at h1
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h1.eventually (Iio_mem_nhds hM))
    exact ⟨K, fun n hn => (hK n hn).le⟩

/-- A rögzített β/2 sejtés cáfolata minden a ≥ 2-re (β = a + r). -/
theorem beta_fel_cafolat {a : ℕ} (ha : 2 ≤ a) : ∃ x : ℕ → ℤ, (∀ n, x n < x (n+1)) ∧
    (∀ n, x (n+2) ≠ a * x (n+1) + x n) ∧ (∃ N, ∀ n ≥ N, |e a x n| ≤ (a + r a) / 2) := by
  obtain ⟨x, h1, h2, h3⟩ := eles ha
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  exact ⟨x, h1, h2, h3 _ (by have := r_pos a; linarith)⟩

/-! ## Erősebb alak: csak a legelső lépés sérülhet

Az állítás és a rövid bizonyítás: Dotti (2026-12-24). A formalizálás, az osztályozás kimondása és a 4. állítás
zárt képletű bizonyítása: Opus (2026-12-24). -/

section elso
variable {a x}

/-- Sértés után: s·u > 1, a következő lépés pontos, és a·s·u < a + r. -/
lemma sertes_utan (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) {m : ℕ} (hm : m ≥ N0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hDs : D a x m = s) :
    1 < (s:ℝ) * u a x (m+1) ∧ D a x (m+1) = 0 ∧ (a:ℝ) * (s * u a x (m+1)) < a + r a := by
  have r0 := r_pos a
  have hD3 := D_three ha N0 hinc he
  have h1 := (state_one ha hs (he m hm) hDs).1
  have h2 := u_succ a x m
  rw [hDs] at h2
  have hge : 1 ≤ (s:ℝ) * u a x (m+1) := by
    rw [h2]; rcases hs with rfl | rfl <;> push_cast at h1 ⊢ <;> nlinarith
  have hne := u_ne_one ha (hinc (m+1) (by omega)) (s := s)
  have hgt : 1 < (s:ℝ) * u a x (m+1) := by
    refine lt_of_le_of_ne hge (fun h => hne ?_)
    rcases hs with rfl | rfl <;> push_cast at h ⊢ <;> linarith
  have habs : (s:ℝ) * u a x (m+1) ≤ |u a x (m+1)| := by
    rcases hs with rfl | rfl <;> push_cast
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have hafter : 1 < |u a x (m+1)| := lt_of_lt_of_le hgt habs
  have hz1 : D a x (m+1) = 0 := by
    rcases hD3 (m+1) (by omega) with h | h | h
    · exact h
    · exact absurd h (no_dev ha (he _ (by omega)) (he _ (by omega)) (hD3 _ (by omega)) hafter
        (Or.inl rfl))
    · exact absurd h (no_dev ha (he _ (by omega)) (he _ (by omega)) (hD3 _ (by omega)) hafter
        (Or.inr rfl))
  refine ⟨hgt, hz1, ?_⟩
  have hle := state_zero (he _ (by omega)) hz1
  have hA0 : (0:ℝ) ≤ a := by positivity
  refine lt_of_le_of_ne (le_trans (mul_le_mul_of_nonneg_left habs hA0) hle) (fun h => ?_)
  refine u_ne_A ha (x := x) (n := m+1) hs ?_
  rcases hs with rfl | rfl <;> push_cast at h ⊢ <;> linarith

/-- **A sértés sávja:** ha az n-edik lépés hibája s = ±1, akkor 1 − 1/a < s·u_n < 1. -/
theorem sertes_savja (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) {m : ℕ} (hm : m ≥ N0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hDs : D a x m = s) : (a:ℝ) - 1 < a * (s * u a x m) ∧ (s:ℝ) * u a x m < 1 := by
  have r0 := r_pos a
  obtain ⟨h1, _, h3⟩ := sertes_utan ha N0 hinc he hm hs hDs
  have h2 := u_succ a x m
  rw [hDs] at h2
  have h4 : (s:ℝ) * u a x (m+1) = 1 + r a - r a * (s * u a x m) := by
    rw [h2]; rcases hs with rfl | rfl <;> push_cast <;> ring
  rw [h4] at h1 h3
  constructor
  · have : r a * ((a:ℝ) - 1) < r a * (a * (s * u a x m)) := by nlinarith
    exact lt_of_mul_lt_mul_left this r0.le
  · have : r a * (s * u a x m) < r a * 1 := by linarith
    exact lt_of_mul_lt_mul_left this r0.le

/-- **Csak az első lépés sérülhet** (Dotti). A főtétel feltételeivel minden n > N0-ra a szabály pontos. -/
theorem csak_az_elso (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) : ∀ n > N0, x (n+2) = a * x (n+1) + x n := by
  suffices h : ∀ n > N0, D a x n = 0 from
    fun n hn => by have := h n hn; unfold D at this; linarith
  have r0 := r_pos a; have hr := r_eq a
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hD3 := D_three ha N0 hinc he
  have hpm : ∀ n ≥ N0, D a x n ≠ 0 → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ D a x n = s := by
    intro n hn hne
    rcases hD3 n hn with h | h | h
    exacts [absurd h hne, ⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hne
  obtain ⟨s, hs, hDs⟩ := hpm (m+1) (by omega) hne
  by_cases hz : D a x m = 0
  · have h1 := (sertes_savja ha N0 hinc he (by omega) hs hDs).1
    have h2 := state_zero (he m (by omega)) hz
    have h3 := u_succ a x m
    rw [hz] at h3
    have h4 : (s:ℝ) * u a x (m+1) ≤ r a * |u a x m| := by
      rw [h3]
      rcases hs with rfl | rfl <;> push_cast
      · nlinarith [neg_abs_le (u a x m)]
      · nlinarith [le_abs_self (u a x m)]
    have h5 : (a:ℝ) * (s * u a x (m+1)) ≤ a * (r a * |u a x m|) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h2 r0.le
    nlinarith
  · obtain ⟨s', hs', hDs'⟩ := hpm m (by omega) hz
    exact hne (sertes_utan ha N0 hinc he (by omega) hs' hDs').2.1

/-! ### Az invariáns ugrása -/

/-- A szabály kvadratikus alakja. -/
def Q (a : ℕ) (p q : ℤ) : ℤ := q ^ 2 - a * p * q - p ^ 2
/-- Az előjellel javított egész invariáns. -/
def I (a : ℕ) (x : ℕ → ℤ) (n : ℕ) : ℤ := (-1) ^ n * Q a (x n) (x (n+1))

/-- Az invariáns ugrása = a hiba szorozva x_n + x_(n+2)-vel, előjellel. -/
theorem I_ugras (n : ℕ) : I a x (n+1) - I a x n = (-1) ^ (n+1) * (D a x n * (x n + x (n+2))) := by
  unfold I Q D; rw [pow_succ]; ring

/-- Ha x_n + x_(n+2) > 0, akkor az invariáns pontosan a szabály sérülésénél ugrik. -/
theorem I_iff {n : ℕ} (h : 0 < x n + x (n+2)) :
    I a x (n+1) = I a x n ↔ x (n+2) = a * x (n+1) + x n := by
  have h1 := I_ugras (a := a) (x := x) n
  constructor
  · intro h2
    rw [h2, sub_self] at h1
    have h3 : D a x n * (x n + x (n+2)) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h (pow_ne_zero _ (by norm_num))
      · exact h
    rcases mul_eq_zero.mp h3 with h4 | h4
    · unfold D at h4; linarith
    · omega
  · intro h2
    have h3 : D a x n = 0 := by unfold D; rw [h2]; ring
    rw [h3] at h1; linarith

/-- **Az invariáns legfeljebb egyszer, a legelső lépésnél ugorhat;** onnantól állandó. -/
theorem I_allando (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) : ∀ n > N0, I a x n = I a x (N0+1) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = N0+1+k := ⟨n - (N0+1), by omega⟩
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := I_ugras (a := a) (x := x) (N0+1+k)
    have h2 : D a x (N0+1+k) = 0 := by
      have := csak_az_elso ha N0 hinc he (N0+1+k) (by omega)
      unfold D; rw [this]; ring
    rw [h2] at h1
    rw [← ih, ← add_assoc]; linarith

/-! ### A megengedett sorozatok teljes osztályozása -/

/-- Pontos szabály és a·|u| < a + r mellett minden későbbi |e| ≤ 1. -/
lemma farok (ha : 2 ≤ a) (N : ℕ) (hD : ∀ n ≥ N, D a x n = 0) (hu : (a:ℝ) * |u a x N| < a + r a) :
    ∀ n ≥ N, |e a x n| ≤ 1 := by
  have r0 := r_pos a; have r1 := r_lt_half ha; have hr := r_eq a
  have hA0 : (0:ℝ) ≤ a := by positivity
  have key : ∀ k, (a:ℝ) * |u a x (N+k)| < a + r a := by
    intro k; induction k with
    | zero => exact hu
    | succ k ih =>
      rw [← add_assoc, u_succ, hD (N+k) (by omega)]
      have h1 : |(1 + r a) * ((0:ℤ):ℝ) - r a * u a x (N+k)| = r a * |u a x (N+k)| := by
        push_cast; rw [mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos r0]
      rw [h1]
      have h2 := mul_nonneg hA0 (abs_nonneg (u a x (N+k)))
      nlinarith
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have h1 := key k
  rw [e_eq_u, hD (N+k) hn, abs_neg]
  have h2 : |(a:ℝ) * r a * u a x (N+k) + r a ^ 2 * ((0:ℤ):ℝ)| = r a * (a * |u a x (N+k)|) := by
    push_cast; rw [mul_zero, add_zero, abs_mul, abs_of_nonneg (by positivity)]; ring
  rw [h2]
  nlinarith

/-- **Osztályozás.** Az x₀ < x₁ kezdetű egész sorozat pontosan akkor nő végig szigorúan |e_n| ≤ 1 mellett, ha az
első lépés után mindenütt pontos a szabály, és vagy az első lépés is pontos és |u₀| < 1 + r/a, vagy az első lépés
hibája s = ±1, és 1 − 1/a < s·u₀ < 1. -/
theorem osztalyozas (ha : 2 ≤ a) (h01 : x 0 < x 1) :
    ((∀ n, x n < x (n+1)) ∧ ∀ n, |e a x n| ≤ 1) ↔
    (∀ n ≥ 1, x (n+2) = a * x (n+1) + x n) ∧
      ((x 2 = a * x 1 + x 0 ∧ (a:ℝ) * |u a x 0| < a + r a) ∨
        ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x 2 = a * x 1 + x 0 + s ∧
          (a:ℝ) - 1 < a * (s * u a x 0) ∧ (s:ℝ) * u a x 0 < 1) := by
  have r0 := r_pos a; have r1 := r_lt_half ha; have hr := r_eq a
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hAz : (2:ℤ) ≤ a := by exact_mod_cast ha
  constructor
  · rintro ⟨hinc, he⟩
    have hi : ∀ n ≥ 0, x n < x (n+1) := fun n _ => hinc n
    have hee : ∀ n ≥ 0, |e a x n| ≤ 1 := fun n _ => he n
    refine ⟨fun n hn => csak_az_elso ha 0 hi hee n (by omega), ?_⟩
    rcases D_three ha 0 hi hee 0 le_rfl with h | h | h
    · left
      refine ⟨by unfold D at h; simp only [zero_add] at h; linarith, ?_⟩
      refine lt_of_le_of_ne (state_zero (he 0) h) (fun h' => ?_)
      rcases abs_cases (u a x 0) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] at h'
      · exact u_ne_A ha (x := x) (n := 0) (Or.inl rfl) (by push_cast; linarith)
      · exact u_ne_A ha (x := x) (n := 0) (Or.inr rfl) (by push_cast; linarith)
    · right
      exact ⟨1, Or.inl rfl, by unfold D at h; simp only [zero_add] at h; linarith,
        sertes_savja ha 0 hi hee le_rfl (Or.inl rfl) h⟩
    · right
      exact ⟨-1, Or.inr rfl, by unfold D at h; simp only [zero_add] at h; linarith,
        sertes_savja ha 0 hi hee le_rfl (Or.inr rfl) h⟩
  · rintro ⟨hrec, h0⟩
    have hD : ∀ n ≥ 1, D a x n = 0 := fun n hn => by unfold D; rw [hrec n hn]; ring
    -- x₀ pozitív, különben u₀ ≥ 1 + r
    have hpos : 0 < x 0 := by
      by_contra hc
      push Not at hc
      have h1 : (1:ℤ) ≤ x 1 - (a+1) * x 0 := by nlinarith
      have h2 : (1:ℤ) ≤ x 1 - x 0 := by omega
      have h1' : (1:ℝ) ≤ ((x 1 - (a+1) * x 0 : ℤ) : ℝ) := by exact_mod_cast h1
      have h2' : (1:ℝ) ≤ ((x 1 - x 0 : ℤ) : ℝ) := by exact_mod_cast h2
      have h3 : 1 + r a ≤ u a x 0 := by rw [u_int]; nlinarith
      rcases h0 with ⟨_, h⟩ | ⟨s, hs, _, h4, h5⟩
      · rw [abs_of_nonneg (by linarith)] at h; nlinarith
      · rcases hs with rfl | rfl <;> push_cast at h4 h5 <;> nlinarith
    have hx2 : x 1 < x 2 := by
      rcases h0 with ⟨h, _⟩ | ⟨s, hs, h, _⟩
      · rw [h]; nlinarith
      · rw [h]; rcases hs with rfl | rfl <;> nlinarith
    have hinc : ∀ n, 0 < x n ∧ x n < x (n+1) ∧ x (n+1) < x (n+2) := by
      intro n; induction n with
      | zero => exact ⟨hpos, h01, hx2⟩
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨by omega, h3, ?_⟩
        rw [hrec (n+1) (by omega)]; nlinarith
    refine ⟨fun n => (hinc n).2.1, ?_⟩
    rcases h0 with ⟨h, h'⟩ | ⟨s, hs, h, h4, h5⟩
    · have hDa : ∀ n ≥ 0, D a x n = 0 := by
        intro n _
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · unfold D; simp only [zero_add]; rw [h]; ring
        · exact hD n hn
      exact fun n => farok ha 0 hDa h' n (Nat.zero_le n)
    · have hD0 : D a x 0 = s := by unfold D; simp only [zero_add]; rw [h]; ring
      have hu1 := u_succ a x 0
      rw [hD0, zero_add] at hu1
      have hsu : (s:ℝ) * u a x 1 = 1 + r a - r a * (s * u a x 0) := by
        rw [hu1]; rcases hs with rfl | rfl <;> push_cast <;> ring
      have habs : |u a x 1| = s * u a x 1 := by
        have : 0 < (s:ℝ) * u a x 1 := by rw [hsu]; nlinarith
        rcases hs with rfl | rfl <;> push_cast at this ⊢
        · rw [one_mul] at this ⊢; exact abs_of_pos this
        · rw [neg_one_mul] at this ⊢; exact abs_of_neg (by linarith)
      have h1 : (a:ℝ) * |u a x 1| < a + r a := by rw [habs, hsu]; nlinarith
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hsp : 0 < (s:ℝ) * u a x 0 := by
          by_contra hc; push Not at hc; nlinarith
        rw [e_eq_u, hD0, abs_neg, abs_le]
        have h6 := mul_pos (mul_pos (by linarith : (0:ℝ) < a) r0) hsp
        have h7 : (a:ℝ) * r a * (s * u a x 0) < a * r a * 1 :=
          mul_lt_mul_of_pos_left h5 (mul_pos (by linarith) r0)
        rcases hs with rfl | rfl <;> push_cast at h6 h7 ⊢ <;> constructor <;> nlinarith
      · exact farok ha 1 hD h1 n hn

/-! ### Minden a ≥ 2-re végtelen sok sorozat pontosan egy sértéssel (zárt képletű kezdőpárral) -/

/-- Adott kezdőpár, az első lépésben −1 hibával, utána pontos szabállyal. -/
def egysertes (a : ℕ) (p q : ℤ) : ℕ → ℤ
  | 0 => p
  | 1 => q
  | 2 => a * q + p - 1
  | (n+3) => a * egysertes a p q (n+2) + egysertes a p q (n+1)

/-- A kezdőpárhoz tartozó állapot. -/
noncomputable def U (a : ℕ) (p q : ℤ) : ℝ := ((q - (a+1) * p : ℤ) : ℝ) + ((q - p : ℤ) : ℝ) * r a

/-- A pontos szabály 0, 1 kezdetű megoldása. -/
def w (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n+2) => a * w a (n+1) + w a n

lemma w_ge {a : ℕ} (ha : 2 ≤ a) : ∀ n : ℕ, (n:ℤ) ≤ w a n ∧ w a n < w a (n+1) := by
  have hAz : (2:ℤ) ≤ a := by exact_mod_cast ha
  intro n; induction n with
  | zero => simp [w]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : w a (n+1+1) = a * w a (n+1) + w a n := by rw [w]
    refine ⟨by push_cast; omega, ?_⟩
    rw [h3]; nlinarith

lemma U_w (a : ℕ) : ∀ n : ℕ, U a (w a n) (w a (n+1)) = (-(r a)) ^ n * (1 + r a) := by
  intro n; induction n with
  | zero => simp [U, w]
  | succ n ih =>
    have h3 : w a (n+1+1) = a * w a (n+1) + w a n := by rw [w]
    rw [pow_succ, mul_right_comm, ← ih, h3]
    unfold U; push_cast
    linear_combination ((w a (n+1) : ℝ) - w a n) * r_eq a

/-- A zárt kezdőpár állapota: x₀ = a², x₁ = a³ + a − 1 (a = 2: 4, 9) esetén u₀ = −1 + r²(1 − r − r²). -/
lemma U_kezdo (a : ℕ) : U a ((a:ℤ)^2) ((a:ℤ)^3 + a - 1) + 1 = r a ^ 2 * (1 - r a - r a ^ 2) := by
  unfold U; push_cast
  linear_combination ((a:ℝ)^2 - a + r a ^ 2 + r a * (1 - a)) * r_eq a

/-- Ez a kezdőpár minden a ≥ 2-re a sértés sávjában van. -/
lemma kezdopar {a : ℕ} (ha : 2 ≤ a) : -1 < U a ((a:ℤ)^2) ((a:ℤ)^3 + a - 1) ∧
    a * (U a ((a:ℤ)^2) ((a:ℤ)^3 + a - 1) + 1) < 1 := by
  have r0 := r_pos a; have r1 := r_lt_half ha; have hr := r_eq a
  have h1 : 0 < 1 - r a - r a ^ 2 := by nlinarith
  have h2 : 0 < r a ^ 2 * (1 - r a - r a ^ 2) := by positivity
  constructor
  · have := U_kezdo a; linarith
  · rw [U_kezdo]
    have h3 : (a:ℝ) * (r a ^ 2 * (1 - r a - r a ^ 2)) = r a * (1 - r a ^ 2) * (1 - r a - r a ^ 2) := by
      linear_combination (r a * (1 - r a - r a ^ 2)) * hr
    rw [h3]
    have h4 : r a * (1 - r a ^ 2) < 1 := by nlinarith [pow_pos r0 3]
    have h5 : 0 < r a * (1 - r a ^ 2) := mul_pos r0 (by nlinarith)
    nlinarith

/-- **Zárt példa minden a ≥ 2-re:** a², a³ + a − 1, a⁴ + 2a² − a − 1, …; mindig |e_n| ≤ 1, és csak az első lépés sérül. -/
theorem zart_pelda {a : ℕ} (ha : 2 ≤ a) :
    let x := egysertes a ((a:ℤ)^2) ((a:ℤ)^3 + a - 1)
    (∀ n, x n < x (n+1)) ∧ (∀ n, |e a x n| ≤ 1) ∧ x 2 = (a:ℤ)^4 + 2*a^2 - a - 1 ∧
      x 2 = a * x 1 + x 0 - 1 ∧ ∀ n ≥ 1, x (n+2) = a * x (n+1) + x n := by
  intro x
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hAz : (2:ℤ) ≤ a := by exact_mod_cast ha
  obtain ⟨h1, h2⟩ := kezdopar ha
  have hx0 : x 0 = (a:ℤ)^2 := rfl
  have hx1 : x 1 = (a:ℤ)^3 + a - 1 := rfl
  have hx2 : x 2 = a * x 1 + x 0 - 1 := rfl
  have hrec : ∀ n ≥ 1, x (n+2) = a * x (n+1) + x n := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rfl
  have hu : u a x 0 = U a ((a:ℤ)^2) ((a:ℤ)^3 + a - 1) := by
    rw [u_int]; unfold U; simp only [zero_add, hx0, hx1]
  have hcl := (osztalyozas (x := x) ha (by
      rw [hx0, hx1]; nlinarith [mul_nonneg (sq_nonneg (a:ℤ)) (by linarith : (0:ℤ) ≤ a - 2)])).mpr
    ⟨hrec, Or.inr ⟨-1, Or.inr rfl, by rw [hx2]; ring, by
      rw [hu]; push_cast; push_cast at h2; linarith, by rw [hu]; push_cast; push_cast at h1; linarith⟩⟩
  exact ⟨hcl.1, hcl.2, by rw [hx2, hx1, hx0]; ring, hx2, hrec⟩

/-- **4. állítás.** Minden a ≥ 2-höz és minden K-hoz van K-nál nagyobb kezdőtagú, szigorúan növő egész sorozat,
amelyre mindig |e_n| ≤ 1, az első lépés megsérti a szabályt, és utána minden lépés pontos. -/
theorem vegtelen_sok_egy_sertes {a : ℕ} (ha : 2 ≤ a) (K : ℤ) : ∃ x : ℕ → ℤ, K < x 0 ∧
    (∀ n, x n < x (n+1)) ∧ (∀ n, |e a x n| ≤ 1) ∧ x 2 = a * x 1 + x 0 - 1 ∧
    ∀ n ≥ 1, x (n+2) = a * x (n+1) + x n := by
  have r0 := r_pos a; have r1 := r_lt_half ha
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨h1, h2⟩ := kezdopar ha
  set p : ℤ := (a:ℤ)^2 with hp
  set q : ℤ := (a:ℤ)^3 + a - 1 with hq
  have hlim : Tendsto (fun n : ℕ => U a p q + (-(r a)) ^ n * (1 + r a)) atTop (nhds (U a p q)) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_neg, abs_of_pos r0]; linarith : |(-(r a))| < 1)).mul_const (1 + r a))
  have h2' : U a p q < 1 / a - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hlim.eventually (Ioo_mem_nhds h1 h2')).and
    (eventually_ge_atTop K.toNat)).exists
  have hw := w_ge ha n
  have hUs : U a (p + w a n) (q + w a (n+1)) = U a p q + (-(r a)) ^ n * (1 + r a) := by
    rw [← U_w]; unfold U; push_cast; ring
  rw [← hUs] at hn1 hn2
  have hpq : p < q := by
    have hAz : (2:ℤ) ≤ a := by exact_mod_cast ha
    rw [hp, hq]; nlinarith [mul_nonneg (sq_nonneg (a:ℤ)) (by linarith : (0:ℤ) ≤ a - 2)]
  have hp0 : 0 < p := by rw [hp]; positivity
  let x := egysertes a (p + w a n) (q + w a (n+1))
  have hx0 : x 0 = p + w a n := rfl
  have hx1 : x 1 = q + w a (n+1) := rfl
  have hx2 : x 2 = a * x 1 + x 0 - 1 := rfl
  have hrec : ∀ n ≥ 1, x (n+2) = a * x (n+1) + x n := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rfl
  have hu : u a x 0 = U a (p + w a n) (q + w a (n+1)) := by
    rw [u_int]; unfold U; simp only [zero_add, hx0, hx1]
  have hcl := (osztalyozas (x := x) ha (by rw [hx0, hx1]; omega)).mpr
    ⟨hrec, Or.inr ⟨-1, Or.inr rfl, by rw [hx2]; ring, by
      rw [hu]; push_cast
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)] at hn2
      linarith, by rw [hu]; push_cast; linarith⟩⟩
  refine ⟨x, ?_, hcl.1, hcl.2, hx2, hrec⟩
  rw [hx0]
  have : K ≤ (n:ℤ) := by omega
  omega

/-! ### A norma abszolút értéke is nő a sértésnél (Dotti, 2026-12-24 délután) -/

/-- **A sértésnél |Q| szigorúan nő.** Ha a főtétel feltételei mellett az m-edik lépés megsérti a szabályt, akkor
|Q(x_m, x_(m+1))| < |Q(x_(m+1), x_(m+2))|. (Utána a `csak_az_elso` szerint már nem változik.) -/
theorem norma_no (ha : 2 ≤ a) (N0 : ℕ) (hinc : ∀ n ≥ N0, x n < x (n+1))
    (he : ∀ n ≥ N0, |e a x n| ≤ 1) {m : ℕ} (hm : m ≥ N0) (hD : D a x m ≠ 0) :
    |Q a (x m) (x (m+1))| < |Q a (x (m+1)) (x (m+2))| := by
  have r0 := r_pos a; have hr := r_eq a
  have hA : (2:ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨s, hs, hDs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ D a x m = s := by
    rcases D_three ha N0 hinc he m hm with h | h | h
    exacts [absurd h hD, ⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
  obtain ⟨b1, b2⟩ := sertes_savja ha N0 hinc he hm hs hDs
  have b3 := (sertes_utan ha N0 hinc he hm hs hDs).1
  have hsp : 0 < (s:ℝ) * u a x m := by
    by_contra hc; push Not at hc; nlinarith
  have hx1 : (x m : ℝ) < x (m+1) := by exact_mod_cast hinc m hm
  have hx2 : (x (m+1) : ℝ) < x (m+2) := by exact_mod_cast hinc (m+1) (by omega)
  -- x_m pozitív
  have hx0 : 0 < x m := by
    by_contra hc
    push Not at hc
    have h1 : (1:ℤ) ≤ x (m+1) - (a+1) * x m := by
      have := hinc m hm
      have h0 : (0:ℤ) ≤ a * (-x m) := mul_nonneg (by positivity) (by omega)
      linarith
    have h2 : (1:ℤ) ≤ x (m+1) - x m := by have := hinc m hm; omega
    have h1' : (1:ℝ) ≤ ((x (m+1) - (a+1) * x m : ℤ) : ℝ) := by exact_mod_cast h1
    have h2' : (1:ℝ) ≤ ((x (m+1) - x m : ℤ) : ℝ) := by exact_mod_cast h2
    have h3 : 1 < u a x m := by rw [u_int]; nlinarith
    rcases hs with rfl | rfl <;> push_cast at b2 hsp <;> linarith
  have hx0' : (0:ℝ) < x m := by exact_mod_cast hx0
  have fac : ∀ n, ((Q a (x n) (x (n+1)) : ℤ) : ℝ) = (x (n+1) + r a * x n) * y a x n := by
    intro n; unfold Q y; push_cast
    linear_combination (x n : ℝ) ^ 2 * hr
  have hp1 : 0 < (x (m+1) : ℝ) + r a * x m := by nlinarith
  have hp2 : (x (m+1) : ℝ) + r a * x m < x (m+2) + r a * x (m+1) := by nlinarith
  have habs : ∀ n, 0 < (s:ℝ) * u a x n → (1 + r a) * |y a x n| = s * u a x n := by
    intro n hn
    have h1 : (1 + r a) * |y a x n| = |u a x n| := by
      unfold u; rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + r a)]
    rw [h1]
    rcases hs with rfl | rfl <;> push_cast at hn ⊢
    · rw [one_mul] at hn ⊢; exact abs_of_pos hn
    · rw [neg_one_mul] at hn ⊢; exact abs_of_neg (by linarith)
  have h1 := habs m hsp
  have h2 := habs (m+1) (by linarith)
  have hy : |y a x m| < |y a x (m+1)| := by
    have : (1 + r a) * |y a x m| < (1 + r a) * |y a x (m+1)| := by rw [h1, h2]; linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have f2 : ((Q a (x (m+1)) (x (m+2)) : ℤ) : ℝ) = (x (m+2) + r a * x (m+1)) * y a x (m+1) := fac (m+1)
  have hp3 : 0 < (x (m+2) : ℝ) + r a * x (m+1) := by linarith
  have key : ((|Q a (x m) (x (m+1))| : ℤ) : ℝ) < ((|Q a (x (m+1)) (x (m+2))| : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_abs, fac m, f2, abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp3]
    have := abs_nonneg (y a x m)
    calc _ ≤ (x (m+2) + r a * x (m+1)) * |y a x m| := mul_le_mul_of_nonneg_right hp2.le this
      _ < _ := mul_lt_mul_of_pos_left hy (by linarith)
  exact_mod_cast key

end elso

end FemesInverz

#print axioms FemesInverz.legfeljebb_egy_sertes
#print axioms FemesInverz.femes_inverz
#print axioms FemesInverz.jellemzes
#print axioms FemesInverz.eles
#print axioms FemesInverz.beta_fel_cafolat
#print axioms FemesInverz.sertes_savja
#print axioms FemesInverz.csak_az_elso
#print axioms FemesInverz.I_ugras
#print axioms FemesInverz.I_iff
#print axioms FemesInverz.I_allando
#print axioms FemesInverz.osztalyozas
#print axioms FemesInverz.zart_pelda
#print axioms FemesInverz.vegtelen_sok_egy_sertes
#print axioms FemesInverz.norma_no
