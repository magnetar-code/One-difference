/-
  KettosviszonyKetindexes.lean
  A kétindexes ütközéscsalád: (x, y, x+1) ~ (x+2, y, x+2), és a határpontok a −1/2-hez tartanak.

  K(t; x, y, z) = (1 - t^(x+y))(1 - t^(y+z)) / ((1 - t^(x+y+z))(1 - t^y))
  (betűre ugyanaz a definíció, mint a `KettosviszonyAblak.lean`-ben).

  Rₓ(t)  = 1 + t - 2t² - t^(x+1) + t^(x+4)          = (1 - t)·fₓ(t),
  Rₓ*(t) = t^(x+4)·Rₓ(1/t) = 1 - t³ - 2t^(x+2) + t^(x+3) + t^(x+4),
  fₓ(t)  = 1 + 2t - t^(x+1)(1 + t + t²).

  1. `two_index_identity`: K(x,y,x+1) − K(x+2,y,x+2)
        = −tˣ·tʸ·(Rₓ − t^(x+y+1)·Rₓ*) / ((1 − tʸ)(1 − t^(2x+y+1))(1 − t^(2x+y+4))),
     ezért az ütközés pontosan Rₓ(t) = t^(x+y+1)·Rₓ*(t) (`two_index_collision_iff`), minden x ≥ 0, y ≥ 1.
  2. `row_one_iff`: az x = 1 sor a plasztikus szám családja: (1,y,2) ~ (3,y,3) ⟺ Q(t) = t^(y+2)·Q*(t),
     Q = t³ + 2t² + 3t + 1 (R₁ = (1 − t)²Q, R₁* = (1 − t)²Q*).
  3. `rho_two`: ha Q(s) = 0 (s = −1/p³), akkor f₂(−1 − s) = 0, azaz ρ₂ = −1 − ρ₁.
  4. `root_near_half`: x ≥ 4-re fₓ-nek van gyöke a [−1/2 − δ, −1/2 + δ] sávban, δ = (3/4)^(x+1).
  5. `uniform_collision`: x ≥ 8-ra MINDEN y ≥ 1-hez van ütközés a −1/2 δ-környezetében,
     δ = (3/4)^(x+1) (egyenletesen y-ban); `collisions_accumulate_half`: tetszőleges ε > 0-hoz
     van N, hogy x ≥ N-re minden y-hoz van ütközés |t + 1/2| < ε-nál.
  A −1/2 pontban K injektív (`KettosviszonyMinuszFel.lean`, `half_injective`): az ütközések egy
  ütközésmentes pont körül sűrűsödnek.

  Fordítás: `lake env lean KettosviszonyKetindexes.lean` (csak `import Mathlib`).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R15, 2026-12-16. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

namespace KettosviszonyKetindexes

/-- A négy hányadospont kettősviszonya (ugyanaz, mint `KettosviszonyAblak.K`). -/
noncomputable def K (t : ℝ) (x y z : ℕ) : ℝ :=
  (1 - t ^ (x + y)) * (1 - t ^ (y + z)) / ((1 - t ^ (x + y + z)) * (1 - t ^ y))

lemma pos_one_sub_pow {t : ℝ} (ht : |t| < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < 1 - t ^ n := by
  have h1 : |t| ^ n < 1 := pow_lt_one₀ (abs_nonneg t) ht (by omega)
  have h2 : t ^ n ≤ |t| ^ n := by
    rw [← abs_pow]; exact le_abs_self _
  linarith

/-- Rₓ(t) = 1 + t − 2t² − t^(x+1) + t^(x+4). -/
def R (x : ℕ) (t : ℝ) : ℝ := 1 + t - 2 * t ^ 2 - t ^ (x + 1) + t ^ (x + 4)

/-- Rₓ*(t) = t^(x+4)·Rₓ(1/t). -/
def Rs (x : ℕ) (t : ℝ) : ℝ := 1 - t ^ 3 - 2 * t ^ (x + 2) + t ^ (x + 3) + t ^ (x + 4)

/-- fₓ(t) = 1 + 2t − t^(x+1)(1 + t + t²); Rₓ = (1 − t)·fₓ. -/
def f (x : ℕ) (t : ℝ) : ℝ := 1 + 2 * t - t ^ (x + 1) * (1 + t + t ^ 2)

/-- Q(t) = t³ + 2t² + 3t + 1 és Q*(t) = t³ + 3t² + 2t + 1 (a plasztikus család). -/
def Qp (t : ℝ) : ℝ := t ^ 3 + 2 * t ^ 2 + 3 * t + 1
def Qs (t : ℝ) : ℝ := t ^ 3 + 3 * t ^ 2 + 2 * t + 1

lemma Rs_reverse {t : ℝ} (ht0 : t ≠ 0) (x : ℕ) : Rs x t = t ^ (x + 4) * R x (1 / t) := by
  have hx : t ^ x ≠ 0 := pow_ne_zero _ ht0
  unfold R Rs
  simp only [one_div, inv_pow]
  field_simp
  ring

lemma R_eq_f (x : ℕ) (t : ℝ) : R x t = (1 - t) * f x t := by
  unfold R f; ring

/-- 1. A család azonossága. -/
theorem two_index_identity {t : ℝ} (ht : |t| < 1) (x : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    K t x y (x + 1) - K t (x + 2) y (x + 2) =
      -(t ^ x * t ^ y) * (R x t - t ^ (x + y + 1) * Rs x t) /
        ((1 - t ^ y) * (1 - t ^ (2 * x + y + 1)) * (1 - t ^ (2 * x + y + 4))) := by
  have d1 := (pos_one_sub_pow ht hy).ne'
  have d2 := (pos_one_sub_pow ht (n := 2 * x + y + 1) (by omega)).ne'
  have d3 := (pos_one_sub_pow ht (n := 2 * x + y + 4) (by omega)).ne'
  unfold K R Rs
  rw [show x + y + (x + 1) = 2 * x + y + 1 by ring,
    show x + 2 + y + (x + 2) = 2 * x + y + 4 by ring]
  field_simp
  ring

/-- Az ütközés pontosan Rₓ(t) = t^(x+y+1)·Rₓ*(t). -/
theorem two_index_collision_iff {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) (x : ℕ) {y : ℕ}
    (hy : 1 ≤ y) :
    K t x y (x + 1) = K t (x + 2) y (x + 2) ↔ R x t = t ^ (x + y + 1) * Rs x t := by
  have h := two_index_identity ht x hy
  have d1 := (pos_one_sub_pow ht hy).ne'
  have d2 := (pos_one_sub_pow ht (n := 2 * x + y + 1) (by omega)).ne'
  have d3 := (pos_one_sub_pow ht (n := 2 * x + y + 4) (by omega)).ne'
  have hc : -(t ^ x * t ^ y) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ ht0))
  have hD : (1 - t ^ y) * (1 - t ^ (2 * x + y + 1)) * (1 - t ^ (2 * x + y + 4)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero d1 d2) d3
  constructor
  · intro hK
    have h0 : -(t ^ x * t ^ y) * (R x t - t ^ (x + y + 1) * Rs x t) /
        ((1 - t ^ y) * (1 - t ^ (2 * x + y + 1)) * (1 - t ^ (2 * x + y + 4))) = 0 := by
      rw [← h, hK, sub_self]
    rcases div_eq_zero_iff.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 hc
      · linarith
    · exact absurd h0 hD
  · intro hR
    have : K t x y (x + 1) - K t (x + 2) y (x + 2) = 0 := by
      rw [h, hR, sub_self, mul_zero, zero_div]
    linarith

/-- 2. Az x = 1 sor: R₁ = (1 − t)²·Q és R₁* = (1 − t)²·Q*. -/
lemma row_one_R (t : ℝ) : R 1 t = (1 - t) ^ 2 * Qp t := by unfold R Qp; ring
lemma row_one_Rs (t : ℝ) : Rs 1 t = (1 - t) ^ 2 * Qs t := by unfold Rs Qs; ring

/-- Az x = 1 sor a plasztikus szám családja: (1,y,2) ~ (3,y,3) ⟺ Q(t) = t^(y+2)·Q*(t). -/
theorem row_one_iff {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) {y : ℕ} (hy : 1 ≤ y) :
    K t 1 y 2 = K t 3 y 3 ↔ Qp t = t ^ (y + 2) * Qs t := by
  have h := two_index_collision_iff ht ht0 1 hy
  rw [row_one_R, row_one_Rs, show 1 + y + 1 = y + 2 by ring] at h
  have ht1 : (1 - t) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h1
    have : t = 1 := by linarith
    rw [this, abs_one] at ht; exact lt_irrefl _ ht
  rw [h]
  constructor
  · intro e
    apply mul_left_cancel₀ ht1
    linear_combination e
  · intro e
    rw [e]; ring

/-- 3. ρ₂ = −1 − ρ₁: ha Q(s) = 0, akkor f₂(−1 − s) = 0. -/
theorem rho_two {s : ℝ} (hs : Qp s = 0) : f 2 (-1 - s) = 0 := by
  have e : f 2 (-1 - s) = -((1 - (-1 - s)) * (1 + (-1 - s))) * Qp s := by
    unfold f Qp; ring
  rw [e, hs, mul_zero]

lemma f_cont (x : ℕ) (S : Set ℝ) : ContinuousOn (f x) S := by
  unfold f; fun_prop

lemma abs_pow_le {t c : ℝ} (h : |t| ≤ c) (n : ℕ) : |t ^ n| ≤ c ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) h n

/-- 4. x ≥ 4-re fₓ-nek van gyöke a −1/2 körüli (3/4)^(x+1) sugarú sávban. -/
theorem root_near_half {x : ℕ} (hx : 4 ≤ x) :
    ∃ ρ : ℝ, |ρ + 1 / 2| ≤ (3 / 4 : ℝ) ^ (x + 1) ∧ f x ρ = 0 := by
  set δ : ℝ := (3 / 4 : ℝ) ^ (x + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ (3 / 4 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hδ2 : δ < 1 / 4 := by norm_num at hδ1; linarith
  set a := -1 / 2 - δ with ha
  set b := -1 / 2 + δ with hb
  -- |a|, |b| ≤ 3/4, és 0 < 1 + t + t² ≤ 1 a [−1, 0] sávban
  have bound : ∀ t : ℝ, -3 / 4 ≤ t → t ≤ 0 → |t ^ (x + 1) * (1 + t + t ^ 2)| ≤ δ := by
    intro t h1 h2
    have habs : |t| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have hp := abs_pow_le habs (x + 1)
    have hq0 : 0 < 1 + t + t ^ 2 := by nlinarith
    have hq1 : 1 + t + t ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_of_pos hq0]
    calc |t ^ (x + 1)| * (1 + t + t ^ 2) ≤ δ * 1 :=
          mul_le_mul hp hq1 hq0.le hδ0.le
      _ = δ := mul_one δ
  have ba := abs_le.mp (bound a (by linarith) (by linarith))
  have bb := abs_le.mp (bound b (by linarith) (by linarith))
  have hfa : f x a < 0 := by
    unfold f
    have e : 1 + 2 * a = -2 * δ := by rw [ha]; ring
    linarith [ba.1]
  have hfb : 0 < f x b := by
    unfold f
    have e : 1 + 2 * b = 2 * δ := by rw [hb]; ring
    linarith [bb.2]
  obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := intermediate_value_Icc (by linarith : a ≤ b) (f_cont x _)
    (⟨hfa.le, hfb.le⟩ : (0 : ℝ) ∈ Set.Icc (f x a) (f x b))
  refine ⟨ρ, ?_, hρ⟩
  rw [abs_le]; constructor <;> linarith

/-- G = R − B·R* az A = t^(x+1), B = t^(x+y+1) változókkal. -/
lemma G_eq (x y : ℕ) (t : ℝ) :
    R x t - t ^ (x + y + 1) * Rs x t =
      (1 - t) * (1 + 2 * t) - t ^ (x + 1) * (1 - t ^ 3)
        - t ^ (x + y + 1) * (1 - t ^ 3 + t ^ (x + 1) * (-2 * t + t ^ 2 + t ^ 3)) := by
  unfold R Rs; ring

/-- A hibatag becslése a [−3/5, −2/5] sávban. -/
lemma E_bound {t A B m : ℝ} (h1 : -3 / 5 ≤ t) (h2 : t ≤ -2 / 5) (hA : |A| ≤ m) (hm : m ≤ 1)
    (hB : |B| ≤ 3 / 5 * m) :
    |A * (1 - t ^ 3) + B * (1 - t ^ 3 + A * (-2 * t + t ^ 2 + t ^ 3))| ≤ 28 / 10 * m := by
  have hm0 : 0 ≤ m := le_trans (abs_nonneg A) hA
  have hc0 : 0 ≤ 1 - t ^ 3 := by nlinarith [sq_nonneg t]
  have hc1 : 1 - t ^ 3 ≤ 122 / 100 := by nlinarith [sq_nonneg t, sq_nonneg (t + 3 / 5)]
  have hd0 : 0 ≤ -2 * t + t ^ 2 + t ^ 3 := by nlinarith [sq_nonneg t]
  have hd1 : -2 * t + t ^ 2 + t ^ 3 ≤ 14 / 10 := by nlinarith [sq_nonneg t, sq_nonneg (t + 3 / 5)]
  have hAd : |A * (-2 * t + t ^ 2 + t ^ 3)| ≤ 14 / 10 := by
    rw [abs_mul, abs_of_nonneg hd0]
    calc |A| * (-2 * t + t ^ 2 + t ^ 3) ≤ 1 * (14 / 10) :=
          mul_le_mul (le_trans hA hm) hd1 hd0 zero_le_one
      _ = 14 / 10 := one_mul _
  have hin : |1 - t ^ 3 + A * (-2 * t + t ^ 2 + t ^ 3)| ≤ 262 / 100 := by
    calc |1 - t ^ 3 + A * (-2 * t + t ^ 2 + t ^ 3)|
        ≤ |1 - t ^ 3| + |A * (-2 * t + t ^ 2 + t ^ 3)| := abs_add_le _ _
      _ ≤ 122 / 100 + 14 / 10 := by rw [abs_of_nonneg hc0]; linarith
      _ = 262 / 100 := by norm_num
  have t1 : |A * (1 - t ^ 3)| ≤ m * (122 / 100) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hA hc1 hc0 hm0
  have t2 : |B * (1 - t ^ 3 + A * (-2 * t + t ^ 2 + t ^ 3))| ≤ 3 / 5 * m * (262 / 100) := by
    rw [abs_mul]
    exact mul_le_mul hB hin (abs_nonneg _) (by positivity)
  calc _ ≤ |A * (1 - t ^ 3)| + |B * (1 - t ^ 3 + A * (-2 * t + t ^ 2 + t ^ 3))| :=
        abs_add_le _ _
    _ ≤ m * (122 / 100) + 3 / 5 * m * (262 / 100) := add_le_add t1 t2
    _ ≤ 28 / 10 * m := by nlinarith

/-- 5. x ≥ 8-ra minden y ≥ 1-hez van ütközés |t + 1/2| < (3/4)^(x+1)-nél. -/
theorem uniform_collision {x : ℕ} (hx : 8 ≤ x) {y : ℕ} (hy : 1 ≤ y) :
    ∃ t : ℝ, |t + 1 / 2| < (3 / 4 : ℝ) ^ (x + 1) ∧ K t x y (x + 1) = K t (x + 2) y (x + 2) := by
  set δ : ℝ := (3 / 4 : ℝ) ^ (x + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ (3 / 4 : ℝ) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hδ2 : δ < 1 / 10 := by norm_num at hδ1; linarith
  -- m = (3/5)^(x+1) ≤ (4/5)·δ
  set m : ℝ := (3 / 5 : ℝ) ^ (x + 1) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmδ : m ≤ 4 / 5 * δ := by
    have e : m = (4 / 5 : ℝ) ^ (x + 1) * δ := by
      rw [hm, hδ, ← mul_pow]; norm_num
    have : (4 / 5 : ℝ) ^ (x + 1) ≤ 4 / 5 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num) (by omega : 1 ≤ x + 1)
    rw [e]; exact mul_le_mul_of_nonneg_right this hδ0.le
  set G : ℝ → ℝ := fun t => R x t - t ^ (x + y + 1) * Rs x t with hG
  have Gc : ContinuousOn G (Set.Icc (-1 / 2 - δ) (-1 / 2 + δ)) := by
    rw [hG]; unfold R Rs; fun_prop
  -- a hibatag a sávban
  have err : ∀ t : ℝ, -3 / 5 ≤ t → t ≤ -2 / 5 →
      |t ^ (x + 1) * (1 - t ^ 3) + t ^ (x + y + 1) *
        (1 - t ^ 3 + t ^ (x + 1) * (-2 * t + t ^ 2 + t ^ 3))| ≤ 28 / 10 * m := by
    intro t h1 h2
    have habs : |t| ≤ 3 / 5 := by rw [abs_le]; constructor <;> linarith
    have hA := abs_pow_le habs (x + 1)
    have hB : |t ^ (x + y + 1)| ≤ 3 / 5 * m := by
      have := abs_pow_le habs (x + y + 1)
      have h3 : (3 / 5 : ℝ) ^ (x + y + 1) ≤ (3 / 5) ^ (x + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : (3 / 5 : ℝ) ^ (x + 2) = 3 / 5 * m := by rw [hm]; ring
      linarith
    exact E_bound h1 h2 hA hm1 hB
  set a := -1 / 2 - δ with ha
  set b := -1 / 2 + δ with hb
  have ea := abs_le.mp (err a (by linarith) (by linarith))
  have eb := abs_le.mp (err b (by linarith) (by linarith))
  have hGa : G a < 0 := by
    simp only [hG]; rw [G_eq]
    have h1 : (1 - a) * (1 + 2 * a) ≤ -3 * δ := by rw [ha]; nlinarith
    linarith [ea.1]
  have hGb : 0 < G b := by
    simp only [hG]; rw [G_eq]
    have h1 : 28 / 10 * δ ≤ (1 - b) * (1 + 2 * b) := by rw [hb]; nlinarith
    linarith [eb.2]
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := intermediate_value_Icc (by linarith : a ≤ b) Gc
    (⟨hGa.le, hGb.le⟩ : (0 : ℝ) ∈ Set.Icc (G a) (G b))
  have hat : a < t := by
    rcases eq_or_lt_of_le h1 with e | e
    · rw [← e] at ht; linarith
    · exact e
  have htb : t < b := by
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e] at ht; linarith
    · exact e
  have ht0 : t ≠ 0 := by intro h; linarith
  have htabs : |t| < 1 := by rw [abs_lt]; constructor <;> linarith
  refine ⟨t, by rw [abs_lt]; constructor <;> linarith, ?_⟩
  rw [two_index_collision_iff htabs ht0 x hy]
  simp only [hG] at ht; linarith

/-- Következmény: az ütközések a −1/2-hez tartanak, egyenletesen y-ban. -/
theorem collisions_accumulate_half {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∀ y : ℕ, 1 ≤ y →
      ∃ t : ℝ, |t + 1 / 2| < ε ∧ K t x y (x + 1) = K t (x + 2) y (x + 2) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨n + 8, fun x hx y hy => ?_⟩
  obtain ⟨t, h1, h2⟩ := uniform_collision (by omega : 8 ≤ x) hy
  refine ⟨t, lt_of_lt_of_le h1 ?_, h2⟩
  exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn.le

end KettosviszonyKetindexes
