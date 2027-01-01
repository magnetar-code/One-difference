import Mathlib

namespace AranyszogInverz

noncomputable def r : ℝ := Real.goldenRatio - 1

lemma r_sq : r ^ 2 = 1 - r := by
  have h := Real.goldenRatio_sq
  unfold r; linear_combination h

lemma r_gt : (8:ℝ)/13 < r := by
  unfold r Real.goldenRatio
  have : (29:ℝ)/13 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma r_lt_one : r < 1 := by
  have := Real.goldenRatio_lt_two; unfold r; linarith

lemma r_pos : 0 < r := by linarith [r_gt]

variable (x : ℕ → ℤ)

noncomputable def X (n : ℕ) : ℝ := (x n : ℝ)
noncomputable def y (n : ℕ) : ℝ := X x (n+1) - (1 + r) * X x n
def D (n : ℕ) : ℤ := x (n+2) - x (n+1) - x n
noncomputable def e (n : ℕ) : ℝ := 2 * X x n - X x (n+1) - r^2 * (X x (n+2) - X x (n+1))

lemma D_eq (n : ℕ) : (D x n : ℝ) = y x (n+1) + r * y x n := by
  unfold D y X; push_cast; linear_combination ((x n : ℝ)) * r_sq

lemma e_eq1 (n : ℕ) : e x n = -(y x n) - r^2 * (D x n : ℝ) := by
  unfold D e y X; push_cast; linear_combination (-(x n : ℝ)) * r_sq

lemma e_eq2 (n : ℕ) : e x n = (1 + r) * y x (n+1) - 2 * (D x n : ℝ) := by
  unfold D e y X; push_cast; linear_combination (2 * (x (n+1) : ℝ) - (x (n+2) : ℝ)) * r_sq

lemma e_eq3 (n : ℕ) : e x n = -2 * r * y x n - r^2 * y x (n+1) := by
  unfold e y X; linear_combination (-2 * (x n : ℝ) + (1 - r) * (x (n+1) : ℝ)) * r_sq


lemma r_sq' : r + r ^ 2 = 1 := by linarith [r_sq]
lemma r_cube : r ^ 3 = 2 * r - 1 := by
  have h : r ^ 3 = r * r ^ 2 := by ring
  rw [h, r_sq]; linarith [r_sq]

lemma int_three {z : ℤ} (h : |(z:ℝ)| < 2) : z = -1 ∨ z = 0 ∨ z = 1 := by
  have h1 : (z:ℝ) < 2 := lt_of_abs_lt h
  have h2 : -2 < (z:ℝ) := neg_lt_of_abs_lt h
  have h3 : z < 2 := by exact_mod_cast h1
  have h4 : -2 < z := by exact_mod_cast h2
  omega

/-- Egy eltérésnél (d = s = ±1) az y előjeles értéke legalább r(2 − M). -/
lemma devC {M s yv ev : ℝ} (hs : s = 1 ∨ s = -1) (h : ev = (1 + r) * yv - 2 * s)
    (he : |ev| ≤ M) : r * (2 - M) ≤ s * yv := by
  have hr0 := r_pos
  have habs := abs_le.mp he
  have h1 : 2 - M ≤ (1 + r) * (s * yv) := by
    rcases hs with rfl | rfl <;> nlinarith
  by_contra hc
  push Not at hc
  have h2 : (1 + r) * (s * yv) < (1 + r) * (r * (2 - M)) :=
    mul_lt_mul_of_pos_left hc (by linarith)
  have h3 : (1 + r) * (r * (2 - M)) = 2 - M := by
    have := r_sq'; linear_combination (2 - M) * this
  linarith

/-- Két szomszédos eltérés lehetetlen (g = 1). -/
lemma no_g1 {M s s' y1 y2 : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hM : M < (1 + r) / 2) (hb1 : r * (2 - M) ≤ s * y1) (hb2 : r * (2 - M) ≤ s' * y2)
    (hrec : y2 = s' - r * y1) (hy2 : |y2| < 1) : False := by
  have hr0 := r_pos; have hr1 := r_lt_one; have hr2 := r_sq
  have hy := abs_lt.mp hy2
  have hb : 0 < r * (2 - M) := mul_pos hr0 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hb1 hr0.le
  have hr2M : r ^ 2 * M = M - r * M := by rw [hr2]; ring
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> nlinarith

/-- Két eltérés egy lépés kihagyásával is lehetetlen (g = 2). -/
lemma no_g2 {M s s' y1 y3 : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hM : M < (1 + r) / 2) (hb1 : r * (2 - M) ≤ s * y1) (hb3 : r * (2 - M) ≤ s' * y3)
    (hrec : y3 = s' + r ^ 2 * y1) (hy3 : |y3| < 1) : False := by
  have hr0 := r_pos; have hr1 := r_lt_one; have hr2 := r_sq; have hr8 := r_gt
  have hr3 := r_cube
  have hy := abs_lt.mp hy3
  have hb : 0 < r * (2 - M) := mul_pos hr0 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hb1 (sq_nonneg r)
  -- (2 - M)(3r - 1) > 1
  have hkey : 1 < (2 - M) * (3 * r - 1) := by
    have h1 : (3 - r) / 2 * (3 * r - 1) < (2 - M) * (3 * r - 1) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    nlinarith
  have hexp : r ^ 2 * (r * (2 - M)) = (2 - M) * (3 * r - 1) - r * (2 - M) := by
    have : r ^ 2 * (r * (2 - M)) = r ^ 3 * (2 - M) := by ring
    rw [this, hr3]; ring
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> nlinarith

/-- Három vagy több lépés távolságban két eltérés szintén lehetetlen, ha |y| ≤ M mindkettőnél. -/
lemma no_g3 {M y1 yk s' : ℝ} {k : ℕ} (hk : 3 ≤ k) (_hM0 : 0 ≤ M) (hM : M < (1 + r) / 2)
    (hy1 : |y1| ≤ M) (hyk : |yk| ≤ M) (hs' : |s'| = 1) (hrec : yk = s' + (-r) ^ k * y1) :
    False := by
  have hr0 := r_pos; have hr1 := r_lt_one; have hr3 := r_cube; have hr2 := r_sq
  have hpow : r ^ k ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hr1.le hk
  have h1 : |s'| ≤ |yk| + r ^ k * |y1| := by
    have : s' = yk + (-((-r) ^ k * y1)) := by rw [hrec]; ring
    rw [this]
    calc |yk + -((-r) ^ k * y1)| ≤ |yk| + |-((-r) ^ k * y1)| := abs_add_le _ _
      _ = |yk| + r ^ k * |y1| := by
        rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos hr0]
  have h2 : r ^ k * |y1| ≤ r ^ 3 * M :=
    mul_le_mul hpow hy1 (abs_nonneg _) (by positivity)
  rw [hs', hr3] at *
  nlinarith

/-- **A 11. tétel megfordítása.** Ha egy indextől szigorúan növekvő egész sorozatnál a kettőzés helyének
eltérése az aranyszögtől minden elég nagy indexen legfeljebb `M < φ/2`, akkor egy indextől a sorozat a
Fibonacci-szabályt követi. -/
theorem inverz (N0 : ℕ) (M : ℝ) (hM : M < Real.goldenRatio / 2)
    (hinc : ∀ n ≥ N0, x (n+1) < x (n+2)) (he : ∀ n ≥ N0, |e x n| ≤ M) :
    ∃ N, ∀ n ≥ N, x (n+2) = x (n+1) + x n := by
  have hgr : Real.goldenRatio = 1 + r := by unfold r; ring
  rw [hgr] at hM
  have r0 := r_pos; have r1 := r_lt_one; have r2 := r_sq; have r8 := r_gt
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (he N0 le_rfl)
  -- 1. növekedés
  have hgrow : ∀ n ≥ N0, X x (n+1) < 2 * X x n + M := by
    intro n hn
    have h1 := (abs_le.mp (he n hn)).1
    have h2 : (x (n+1) : ℝ) < x (n+2) := by exact_mod_cast hinc n hn
    unfold e X at h1; unfold X
    have hr2pos : 0 < r ^ 2 := by positivity
    nlinarith [mul_pos hr2pos (sub_pos.mpr h2)]
  have hmono : ∀ n ≥ N0 + 1, X x n < X x (n+1) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := hinc k (by omega); unfold X; exact_mod_cast this
  have hapos : ∀ n ≥ N0 + 1, 0 < X x n + M := by
    intro n hn
    have h1 := hmono n hn; have h2 := hgrow n (by omega); linarith
  have habound : ∀ i, X x (N0 + 1 + i) + M ≤ 2 ^ i * (X x (N0 + 1) + M) := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      have h2 := hgrow (N0 + 1 + i) (by omega)
      have : N0 + 1 + (i+1) = N0 + 1 + i + 1 := by ring
      rw [this, pow_succ]; nlinarith
  have hybound : ∀ i, |y x (N0 + 1 + i)| ≤ (X x (N0 + 1) + 2 * M) * 2 ^ i := by
    intro i
    have ha := habound i
    have hpos := hapos (N0 + 1 + i) (by omega)
    have hm := hmono (N0 + 1 + i) (by omega)
    have hg := hgrow (N0 + 1 + i) (by omega)
    have h2i : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hM2 : M ≤ 2 ^ i * M := by nlinarith
    unfold y
    rw [abs_le]; constructor <;>
      nlinarith [mul_pos r0 hpos, mul_nonneg r0.le hM0, mul_pos (sub_pos.mpr r1) hpos]
  -- 2. összehúzás: |y| ≤ B < 1
  have hden : 0 < 2 * r - r ^ 2 := by nlinarith
  obtain ⟨B, hBdef⟩ : ∃ B, B = M / (2 * r - r ^ 2) := ⟨_, rfl⟩
  have hB : (2 * r - r ^ 2) * B = M := by
    rw [hBdef]; have h2r : (2:ℝ) - r ≠ 0 := by linarith
    field_simp
  have hB0 : 0 ≤ B := by rw [hBdef]; exact div_nonneg hM0 hden.le
  have hB1 : B < 1 := by
    rw [hBdef, div_lt_one hden]; nlinarith
  have hstep : ∀ n ≥ N0, |y x n| - B ≤ (r / 2) * (|y x (n+1)| - B) := by
    intro n hn
    have h1 := he n hn
    rw [e_eq3] at h1
    have h2 : 2 * r * |y x n| ≤ M + r ^ 2 * |y x (n+1)| := by
      have hsplit : 2 * r * y x n = -(-2 * r * y x n - r ^ 2 * y x (n+1)) + -(r ^ 2 * y x (n+1)) := by
        ring
      have h3 : |2 * r * y x n| ≤ |-2 * r * y x n - r ^ 2 * y x (n+1)| + r ^ 2 * |y x (n+1)| := by
        rw [hsplit]
        calc _ ≤ |-(-2 * r * y x n - r ^ 2 * y x (n+1))| + |-(r ^ 2 * y x (n+1))| := abs_add_le _ _
          _ = _ := by rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r)]
      have h4 : |2 * r * y x n| = 2 * r * |y x n| := by
        rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * r)]
      linarith
    have key : 2 * r * (|y x n| - B) ≤ 2 * r * ((r / 2) * (|y x (n+1)| - B)) := by
      nlinarith
    exact le_of_mul_le_mul_left key (by linarith)
  have hiter : ∀ k : ℕ, ∀ n ≥ N0, |y x n| - B ≤ (r / 2) ^ k * (|y x (n+k)| - B) := by
    intro k; induction k with
    | zero => intro n hn; simp
    | succ k ih =>
      intro n hn
      have h1 := ih n hn
      have h2 := hstep (n + k) (by omega)
      have hq : 0 ≤ (r / 2) ^ k := pow_nonneg (by positivity) k
      have : n + (k + 1) = n + k + 1 := by omega
      calc |y x n| - B ≤ (r / 2) ^ k * (|y x (n+k)| - B) := h1
        _ ≤ (r / 2) ^ k * ((r / 2) * (|y x (n+k+1)| - B)) := mul_le_mul_of_nonneg_left h2 hq
        _ = (r / 2) ^ (k+1) * (|y x (n+(k+1))| - B) := by rw [this, pow_succ]; ring
  have hyB : ∀ n ≥ N0 + 1, |y x n| ≤ B := by
    intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = N0 + 1 + i := ⟨n - (N0 + 1), by omega⟩
    set C := X x (N0 + 1) + 2 * M with hC
    have hlim : Filter.Tendsto (fun k : ℕ => C * 2 ^ i * r ^ k) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul (C * 2 ^ i)
      simpa using this
    have hle : ∀ k : ℕ, |y x (N0 + 1 + i)| - B ≤ C * 2 ^ i * r ^ k := by
      intro k
      have h1 := hiter k (N0 + 1 + i) (by omega)
      have h2 := hybound (i + k)
      have hq : 0 ≤ (r / 2) ^ k := pow_nonneg (by positivity) k
      have he' : N0 + 1 + i + k = N0 + 1 + (i + k) := by ring
      calc |y x (N0 + 1 + i)| - B ≤ (r / 2) ^ k * (|y x (N0 + 1 + i + k)| - B) := h1
        _ ≤ (r / 2) ^ k * |y x (N0 + 1 + i + k)| := by nlinarith
        _ ≤ (r / 2) ^ k * (C * 2 ^ (i + k)) := by
            rw [he']; exact mul_le_mul_of_nonneg_left h2 hq
        _ = C * 2 ^ i * r ^ k := by
            rw [pow_add, div_pow]; field_simp
    have := ge_of_tendsto' hlim hle
    linarith
  have hy1 : ∀ n ≥ N0 + 1, |y x n| < 1 := fun n hn => lt_of_le_of_lt (hyB n hn) hB1
  -- 3. az eltérés egész, 0 vagy ±1
  have hD : ∀ n ≥ N0 + 1, D x n = -1 ∨ D x n = 0 ∨ D x n = 1 := by
    intro n hn; apply int_three
    rw [D_eq]
    have h1 := hy1 (n+1) (by omega); have h2 := hy1 n hn
    calc |y x (n+1) + r * y x n| ≤ |y x (n+1)| + |r * y x n| := abs_add_le _ _
      _ = |y x (n+1)| + r * |y x n| := by rw [abs_mul, abs_of_pos r0]
      _ < 2 := by nlinarith [abs_nonneg (y x n)]
  have hsign : ∀ n ≥ N0 + 1, D x n ≠ 0 → ((D x n : ℝ) = 1 ∨ (D x n : ℝ) = -1) := by
    intro n hn h
    rcases hD n hn with h1 | h1 | h1
    · right; rw [h1]; norm_num
    · exact absurd h1 h
    · left; rw [h1]; norm_num
  have hdev : ∀ n ≥ N0 + 1, D x n ≠ 0 → r * (2 - M) ≤ (D x n : ℝ) * y x (n+1) := by
    intro n hn h
    exact devC (hsign n hn h) (e_eq2 x n) (he n (by omega))
  -- 4. két eltérés között legalább három lépés
  have hG : ∀ n ≥ N0 + 1, D x n ≠ 0 → D x (n+1) = 0 ∧ D x (n+2) = 0 := by
    intro n hn h
    have h1 : D x (n+1) = 0 := by
      by_contra h'
      have hrec : y x (n+2) = (D x (n+1) : ℝ) - r * y x (n+1) := by
        have := D_eq x (n+1); linarith
      exact no_g1 (hsign n hn h) (hsign (n+1) (by omega) h') hM (hdev n hn h)
        (hdev (n+1) (by omega) h') hrec (hy1 (n+2) (by omega))
    refine ⟨h1, ?_⟩
    by_contra h'
    have hrec1 : y x (n+2) = - r * y x (n+1) := by
      have := D_eq x (n+1); rw [h1] at this; push_cast at this; linarith
    have hrec : y x (n+3) = (D x (n+2) : ℝ) + r ^ 2 * y x (n+1) := by
      have := D_eq x (n+2); rw [hrec1] at this; linarith
    exact no_g2 (hsign n hn h) (hsign (n+2) (by omega) h') hM (hdev n hn h)
      (hdev (n+2) (by omega) h') hrec (hy1 (n+3) (by omega))
  -- eltérésnél |y| ≤ M
  have hyM : ∀ n ≥ N0 + 1, D x n ≠ 0 → |y x (n+1)| ≤ M := by
    intro n hn h
    have h0 := (hG n hn h).1
    have := e_eq1 x (n+1); rw [h0] at this; push_cast at this
    have h2 := he (n+1) (by omega)
    rw [this] at h2; simpa using h2
  -- 5. egy eltérés után nincs több
  have hprop : ∀ n0 ≥ N0 + 1, D x n0 ≠ 0 →
      ∀ k ≥ 1, D x (n0 + k) = 0 ∧ y x (n0 + k + 1) = (-r) ^ k * y x (n0 + 1) := by
    intro n0 hn0 h0 k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hz := (hG n0 hn0 h0).1
      refine ⟨hz, ?_⟩
      have := D_eq x (n0+1); rw [hz] at this; push_cast at this
      rw [pow_one]; linarith
    | succ k hk ih =>
      obtain ⟨ihD, ihy⟩ := ih
      have hz : D x (n0 + (k+1)) = 0 := by
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · have : k = 1 := by omega
          subst this; exact (hG n0 hn0 h0).2
        · by_contra h'
          have hn' : n0 + (k+1) ≥ N0 + 1 := by omega
          have hrec : y x (n0 + (k+1) + 1) = (D x (n0 + (k+1)) : ℝ) + (-r) ^ (k+1) * y x (n0 + 1) := by
            have := D_eq x (n0 + (k+1))
            have e1 : n0 + (k+1) = n0 + k + 1 := by omega
            rw [e1] at this ⊢; rw [ihy] at this; rw [pow_succ]; linarith
          have habs : |(D x (n0 + (k+1)) : ℝ)| = 1 := by
            rcases hsign _ hn' h' with h2 | h2 <;> rw [h2] <;> norm_num
          exact no_g3 (by omega : 3 ≤ k + 1) hM0 hM (hyM n0 hn0 h0) (hyM _ hn' h') habs hrec
      refine ⟨hz, ?_⟩
      have := D_eq x (n0 + (k+1)); rw [hz] at this; push_cast at this
      have e1 : n0 + (k+1) = n0 + k + 1 := by omega
      rw [e1] at this ⊢; rw [ihy] at this; rw [pow_succ]; linarith
  -- 6. befejezés
  by_cases hex : ∃ n ≥ N0 + 1, D x n ≠ 0
  · obtain ⟨n0, hn0, h0⟩ := hex
    refine ⟨n0 + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = n0 + k := ⟨n - n0, by omega⟩
    have := (hprop n0 hn0 h0 k (by omega)).1
    unfold D at this; omega
  · push Not at hex
    refine ⟨N0 + 1, fun n hn => ?_⟩
    have := hex n hn
    unfold D at this; omega

end AranyszogInverz
