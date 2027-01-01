import Spek.AranyszogInverz

/-!
# A 11. tétel megfordítása a határon: M = φ/2 is elég

ChatGPT (Sol-6) kézi levezetése (2026-12-21, `04/2026-12-21_Sol6_AranyszogInverz_PontosKuszob_KeziBizonyitas.md`):
ha egy indextől MINDEN hibára |e_n| ≤ φ/2 (nem szigorúan), az összeadási szabály akkor is kikényszerül.
Az 1 és 2 lépéses kizárásnak szigorú tartaléka van; a 3 lépéses egyenlőségi esetet φ irracionalitása zárja ki:
egész a, b mellett |a − φ·b| ≠ φ/2.
A fél Fibonacci-sorozat (`AranyszogInverzEles`) nem ellenpélda: ott |e_n| > φ/2 végtelen sok helyen.
-/

namespace AranyszogInverz

variable (x : ℕ → ℤ)

/-- Egész a, b mellett a − φ·b ≠ ±φ/2. -/
lemma int_ne_half (a b : ℤ) : |(a : ℝ) - (1 + r) * b| ≠ (1 + r) / 2 := by
  have hgr : (1 + r) = Real.goldenRatio := by unfold r; ring
  rw [hgr]
  intro h
  have hirr := Real.goldenRatio_irrational
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rcases abs_eq (by positivity) |>.mp h with h1 | h1
  · -- 2a = φ(2b + 1)
    have hq : Real.goldenRatio = ((2 * a : ℤ) : ℝ) / ((2 * b + 1 : ℤ) : ℝ) := by
      have hne : ((2 * b + 1 : ℤ) : ℝ) ≠ 0 := by
        have : (2 * b + 1 : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      rw [eq_div_iff hne]; push_cast; linear_combination (-2) * h1
    exact hirr ⟨((2 * a : ℤ) : ℚ) / ((2 * b + 1 : ℤ) : ℚ), by rw [hq]; push_cast; ring⟩
  · have hq : Real.goldenRatio = ((2 * a : ℤ) : ℝ) / ((2 * b - 1 : ℤ) : ℝ) := by
      have hne : ((2 * b - 1 : ℤ) : ℝ) ≠ 0 := by
        have : (2 * b - 1 : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      rw [eq_div_iff hne]; push_cast; linear_combination (-2) * h1
    exact hirr ⟨((2 * a : ℤ) : ℚ) / ((2 * b - 1 : ℤ) : ℚ), by rw [hq]; push_cast; ring⟩

lemma y_ne_half (n : ℕ) : |y x n| ≠ (1 + r) / 2 := by
  unfold y X; exact int_ne_half (x (n+1)) (x n)

lemma no_g1h {M s s' y1 y2 : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hM : M ≤ (1 + r) / 2) (hb1 : r * (2 - M) ≤ s * y1) (hb2 : r * (2 - M) ≤ s' * y2)
    (hrec : y2 = s' - r * y1) (hy2 : |y2| < 1) : False := by
  have hr0 := r_pos; have hr1 := r_lt_one; have hr2 := r_sq
  have hy := abs_lt.mp hy2
  have hb : 0 < r * (2 - M) := mul_pos hr0 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hb1 hr0.le
  have hr2M : r ^ 2 * M = M - r * M := by rw [hr2]; ring
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> nlinarith

lemma no_g2h {M s s' y1 y3 : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hM : M ≤ (1 + r) / 2) (hb1 : r * (2 - M) ≤ s * y1) (hb3 : r * (2 - M) ≤ s' * y3)
    (hrec : y3 = s' + r ^ 2 * y1) (hy3 : |y3| < 1) : False := by
  have hr0 := r_pos; have hr1 := r_lt_one; have hr2 := r_sq; have hr8 := r_gt
  have hr3 := r_cube
  have hy := abs_lt.mp hy3
  have hb : 0 < r * (2 - M) := mul_pos hr0 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hb1 (sq_nonneg r)
  have hkey : 1 < (2 - M) * (3 * r - 1) := by
    have h1 : (3 - r) / 2 * (3 * r - 1) ≤ (2 - M) * (3 * r - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hexp : r ^ 2 * (r * (2 - M)) = (2 - M) * (3 * r - 1) - r * (2 - M) := by
    have : r ^ 2 * (r * (2 - M)) = r ^ 3 * (2 - M) := by ring
    rw [this, hr3]; ring
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> nlinarith

lemma no_g3h {y1 yk s' : ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hy1 : |y1| < (1 + r) / 2) (hyk : |yk| ≤ (1 + r) / 2) (hs' : |s'| = 1)
    (hrec : yk = s' + (-r) ^ k * y1) : False := by
  have hr0 := r_pos; have hr1 := r_lt_one; have hr3 := r_cube; have hr2 := r_sq
  have hpow : r ^ k ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hr1.le hk
  have hrk : 0 < r ^ k := pow_pos hr0 k
  have h1 : |s'| ≤ |yk| + r ^ k * |y1| := by
    have : s' = yk + (-((-r) ^ k * y1)) := by rw [hrec]; ring
    rw [this]
    calc |yk + -((-r) ^ k * y1)| ≤ |yk| + |-((-r) ^ k * y1)| := abs_add_le _ _
      _ = |yk| + r ^ k * |y1| := by
        rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos hr0]
  have h2 : r ^ k * |y1| < r ^ 3 * ((1 + r) / 2) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hy1 hrk) (mul_le_mul_of_nonneg_right hpow (by linarith))
  rw [hs', hr3] at *
  nlinarith

/-- **A 11. tétel megfordítása a határon.** Ha egy indextől szigorúan növekvő egész sorozatnál minden elég
nagy indexen |e_n| ≤ M és M ≤ φ/2 (az egyenlőség is megengedett), akkor egy indextől
x(n+2) = x(n+1) + x(n). -/
theorem inverz_hatar (N0 : ℕ) (M : ℝ) (hM : M ≤ Real.goldenRatio / 2)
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
      exact no_g1h (hsign n hn h) (hsign (n+1) (by omega) h') hM (hdev n hn h)
        (hdev (n+1) (by omega) h') hrec (hy1 (n+2) (by omega))
    refine ⟨h1, ?_⟩
    by_contra h'
    have hrec1 : y x (n+2) = - r * y x (n+1) := by
      have := D_eq x (n+1); rw [h1] at this; push_cast at this; linarith
    have hrec : y x (n+3) = (D x (n+2) : ℝ) + r ^ 2 * y x (n+1) := by
      have := D_eq x (n+2); rw [hrec1] at this; linarith
    exact no_g2h (hsign n hn h) (hsign (n+2) (by omega) h') hM (hdev n hn h)
      (hdev (n+2) (by omega) h') hrec (hy1 (n+3) (by omega))
  -- eltérésnél |y| ≤ M
  have hyM : ∀ n ≥ N0 + 1, D x n ≠ 0 → |y x (n+1)| ≤ M := by
    intro n hn h
    have h0 := (hG n hn h).1
    have := e_eq1 x (n+1); rw [h0] at this; push_cast at this
    have h2 := he (n+1) (by omega)
    rw [this] at h2; simpa using h2
  -- a határon: |y| = φ/2 egész x mellett lehetetlen (φ irracionális)
  have hyMs : ∀ n ≥ N0 + 1, D x n ≠ 0 → |y x (n+1)| < (1 + r) / 2 := by
    intro n hn h
    exact lt_of_le_of_ne (le_trans (hyM n hn h) hM) (y_ne_half x (n+1))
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
          exact no_g3h (by omega : 3 ≤ k + 1) (hyMs n0 hn0 h0) (le_trans (hyM _ hn' h') hM) habs hrec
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
