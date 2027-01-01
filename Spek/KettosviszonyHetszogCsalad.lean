/-
  KettosviszonyHetszogCsalad.lean
  A negatív határ szerkezete: a hétszög egy család első tagja, a család a plasztikus számhoz tart.

  K(t; x, y, z) = (1 - t^(x+y))(1 - t^(y+z)) / ((1 - t^(x+y+z))(1 - t^y)).
  Q(t) = t³ + 2t² + 3t + 1, Q*(t) = t³ Q(1/t) = t³ + 3t² + 2t + 1.

  1. `family_identity`: K(1, y, 2) − K(3, y, 3) = −t^(y+1)(1 − t)²(Q(t) − t^(y+2)Q*(t)) / (…),
     ezért az (1, y, 2) ~ (3, y, 3) ütközés pontosan Q(t) = t^(y+2)·Q*(t) (`family_collision_iff`).
  2. `plastic_root`: ha p³ = p + 1 (p a plasztikus szám), akkor Q(−1/p³) = 0; Q szigorúan nő,
     így −1/p³ az egyetlen valós gyöke (`Q_strict`).
  3. `accumulate_inside`, `accumulate_outside`: a család ütközési pontjai −1/p³-hoz tartanak,
     páros y-ra belülről (|t| < 1/p³), páratlan y-ra kívülről.
  4. `hept_cubic`, `hept_value`: ha P(t) = t⁶ + 4t⁵ + 6t⁴ + 7t³ + 6t² + 4t + 1 = 0 (ez az y = 2 tag,
     a negatív határ), akkor w = t + 1/t + 1 a w³ + w² − 2w − 1 = 0 gyöke (a 2cos(2kπ/7) számok
     minimálpolinomja), és K(t; 1, 2, 2) = w² − 2.

  Párhuzam: a pozitív határ 1/φ², ahol x = 1/t-re (x − 1)² = x (φ² = φ + 1);
  a negatív család határa −1/p³, ahol x = −1/t-re (x − 1)³ = x (p³ = p + 1).

  Fordítás: `lake env lean KettosviszonyHetszogCsalad.lean` (az `Ablak` könyvtárra épül).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R10, 2026-12-16. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Spek.KettosviszonyAblak

namespace KettosviszonyAblak

/-- Q(t) = t³ + 2t² + 3t + 1. -/
def Qp (t : ℝ) : ℝ := t ^ 3 + 2 * t ^ 2 + 3 * t + 1

/-- Q*(t) = t³ Q(1/t) = t³ + 3t² + 2t + 1. -/
def Qs (t : ℝ) : ℝ := t ^ 3 + 3 * t ^ 2 + 2 * t + 1

/-- A hétszög-polinom (az y = 2 tag). -/
def Ph (t : ℝ) : ℝ := t ^ 6 + 4 * t ^ 5 + 6 * t ^ 4 + 7 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1

/-- 1. A család azonossága. -/
theorem family_identity {t : ℝ} (ht : |t| < 1) {y : ℕ} (hy : 1 ≤ y) :
    K t 1 y 2 - K t 3 y 3 =
      -t ^ (y + 1) * (1 - t) ^ 2 * (Qp t - t ^ (y + 2) * Qs t) /
        ((1 - t ^ y) * (1 - t ^ (y + 3)) * (1 - t ^ (y + 6))) := by
  have d1 := (pos_one_sub_pow ht hy).ne'
  have d2 := (pos_one_sub_pow ht (n := y + 3) (by omega)).ne'
  have d3 := (pos_one_sub_pow ht (n := y + 6) (by omega)).ne'
  have d4 := (pos_one_sub_pow ht (n := 1 + y + 2) (by omega)).ne'
  have d5 := (pos_one_sub_pow ht (n := 3 + y + 3) (by omega)).ne'
  have e1 : (1 : ℝ) - t ^ (1 + y + 2) = 1 - t ^ (y + 3) := by ring_nf
  have e2 : (1 : ℝ) - t ^ (3 + y + 3) = 1 - t ^ (y + 6) := by ring_nf
  unfold K Qp Qs
  rw [e1, e2]
  field_simp
  ring

/-- Az ütközés pontosan Q(t) = t^(y+2)·Q*(t). -/
theorem family_collision_iff {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) {y : ℕ} (hy : 1 ≤ y) :
    K t 1 y 2 = K t 3 y 3 ↔ Qp t = t ^ (y + 2) * Qs t := by
  have h := family_identity ht hy
  have d1 := (pos_one_sub_pow ht hy).ne'
  have d2 := (pos_one_sub_pow ht (n := y + 3) (by omega)).ne'
  have d3 := (pos_one_sub_pow ht (n := y + 6) (by omega)).ne'
  have ht1 : (1 - t) ≠ 0 := by
    intro h1; have : t = 1 := by linarith
    rw [this, abs_one] at ht; exact lt_irrefl _ ht
  have hc : -t ^ (y + 1) * (1 - t) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht0)) (pow_ne_zero _ ht1)
  have hD : (1 - t ^ y) * (1 - t ^ (y + 3)) * (1 - t ^ (y + 6)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero d1 d2) d3
  constructor
  · intro hK
    have h0 : -t ^ (y + 1) * (1 - t) ^ 2 * (Qp t - t ^ (y + 2) * Qs t) /
        ((1 - t ^ y) * (1 - t ^ (y + 3)) * (1 - t ^ (y + 6))) = 0 := by rw [← h, hK, sub_self]
    rcases div_eq_zero_iff.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 hc
      · linarith
    · exact absurd h0 hD
  · intro hQ
    have : K t 1 y 2 - K t 3 y 3 = 0 := by rw [h, hQ, sub_self, mul_zero, zero_div]
    linarith

/-- Q szigorúan nő (minden valós t-re). -/
theorem Q_strict {a b : ℝ} (hab : a < b) : Qp a < Qp b := by
  unfold Qp
  have hpos : 0 < a ^ 2 + a * b + b ^ 2 + 2 * (a + b) + 3 := by
    nlinarith [sq_nonneg (a + b + 4 / 3), sq_nonneg (a - b)]
  have e : (b ^ 3 + 2 * b ^ 2 + 3 * b + 1) - (a ^ 3 + 2 * a ^ 2 + 3 * a + 1) =
      (b - a) * (a ^ 2 + a * b + b ^ 2 + 2 * (a + b) + 3) := by ring
  have := mul_pos (sub_pos.mpr hab) hpos
  linarith

/-- A plasztikus szám létezik: 1 < p < 2, p³ = p + 1. -/
theorem plastic_exists : ∃ p : ℝ, 1 < p ∧ p < 2 ∧ p ^ 3 = p + 1 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨p, ⟨h1, h2⟩, hp⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 3 - 1 - 1) ((2 : ℝ) ^ 3 - 2 - 1))
  simp only at hp
  refine ⟨p, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le h1 with e | e
    · rw [← e] at hp; norm_num at hp
    · exact e
  · rcases eq_or_lt_of_le h2 with e | e
    · rw [e] at hp; norm_num at hp
    · exact e

/-- 2. Q(−1/p³) = 0, ha p³ = p + 1. -/
theorem plastic_root {p : ℝ} (hp0 : 0 < p) (hp : p ^ 3 = p + 1) : Qp (-1 / p ^ 3) = 0 := by
  have hx : (p ^ 3 - 1) ^ 3 = p ^ 3 := by
    have : p ^ 3 - 1 = p := by linarith
    rw [this]
  have hp3 : p ^ 3 ≠ 0 := by positivity
  unfold Qp
  field_simp
  nlinarith [hx]

/-- −1/p³ a (−1/2, 0) sávban van. -/
lemma plastic_band {p : ℝ} (hp1 : 1 < p) (hp : p ^ 3 = p + 1) :
    -1 / 2 < -1 / p ^ 3 ∧ -1 / p ^ 3 < 0 := by
  have h3 : 2 < p ^ 3 := by linarith
  have hp3 : 0 < p ^ 3 := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hp3]; linarith
  · exact div_neg_of_neg_of_pos (by norm_num) hp3

/-- Q* pozitív a (−1/2, 0) sávban, és legfeljebb 7 a (−1, 0) sávban. -/
lemma Qs_bounds {t : ℝ} (h0 : -1 / 2 < t) (h1 : t < 0) : 0 < Qs t ∧ Qs t ≤ 7 := by
  have e : Qs t = (t + 1) ^ 3 - t := by unfold Qs; ring
  have hp : 0 < (t + 1) ^ 3 := pow_pos (by linarith) 3
  have hq : (t + 1) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [e]; constructor <;> linarith

/-- A család függvénye: G(t) = Q(t) − t^(y+2)·Q*(t). -/
noncomputable def Gf (y : ℕ) (t : ℝ) : ℝ := Qp t - t ^ (y + 2) * Qs t

lemma Gf_cont (y : ℕ) (S : Set ℝ) : ContinuousOn (Gf y) S := by
  unfold Gf Qp Qs; fun_prop

/-- 3a. Páros y-ra az ütközések belülről tartanak −1/p³-hoz. -/
theorem accumulate_inside {p : ℝ} (hp1 : 1 < p) (hp : p ^ 3 = p + 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ, Even y ∧ 2 ≤ y ∧ ∃ t : ℝ, -1 / p ^ 3 < t ∧ t < -1 / p ^ 3 + δ ∧
      K t 1 y 2 = K t 3 y 3 := by
  obtain ⟨ha1, ha2⟩ := plastic_band hp1 hp
  set a := -1 / p ^ 3 with ha
  have hQa : Qp a = 0 := plastic_root (by linarith) hp
  -- b: a kicsit nagyobb, de negatív pont
  set b := a + min (δ / 2) (-a / 2) with hb
  have hm1 : min (δ / 2) (-a / 2) ≤ δ / 2 := min_le_left _ _
  have hm2 : min (δ / 2) (-a / 2) ≤ -a / 2 := min_le_right _ _
  have hm0 : 0 < min (δ / 2) (-a / 2) := lt_min (by linarith) (by linarith)
  have hab : a < b := by linarith
  have hb0 : b < 0 := by linarith
  have hbd : b < a + δ := by linarith
  have hQb : 0 < Qp b := by have := Q_strict hab; linarith
  set q := b ^ 2 with hq
  have hq0 : 0 < q := by rw [hq]; nlinarith
  have hq1 : q < 1 := by
    have : -1 < b := by linarith
    nlinarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < Qp b / 7) hq1
  refine ⟨2 * n + 2, ⟨n + 1, by ring⟩, by omega, ?_⟩
  -- G(a) < 0 < G(b)
  have hGa : Gf (2 * n + 2) a < 0 := by
    unfold Gf; rw [hQa]
    have e : a ^ (2 * n + 2 + 2) = (a ^ 2) ^ (n + 2) := by rw [← pow_mul]; ring_nf
    have hpos : 0 < a ^ (2 * n + 2 + 2) := by rw [e]; positivity
    have := (Qs_bounds ha1 ha2).1
    nlinarith [mul_pos hpos this]
  have hGb : 0 < Gf (2 * n + 2) b := by
    unfold Gf
    have e : b ^ (2 * n + 2 + 2) = q ^ (n + 2) := by rw [hq, ← pow_mul]; ring_nf
    have hle : q ^ (n + 2) ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    obtain ⟨_, hs7⟩ := Qs_bounds (by linarith) hb0
    have hs0 := (Qs_bounds (by linarith) hb0).1
    have hqn : 0 < q ^ (n + 2) := by positivity
    have : q ^ (n + 2) * Qs b ≤ q ^ n * 7 :=
      mul_le_mul hle hs7 hs0.le (by positivity)
    rw [e]; nlinarith
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := intermediate_value_Icc hab.le (Gf_cont (2 * n + 2) _)
    (⟨hGa.le, hGb.le⟩ : (0 : ℝ) ∈ Set.Icc (Gf (2 * n + 2) a) (Gf (2 * n + 2) b))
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
  refine ⟨t, hat, by linarith, ?_⟩
  rw [family_collision_iff htabs ht0 (by omega)]
  unfold Gf at ht; linarith

/-- 3b. Páratlan y-ra az ütközések kívülről tartanak −1/p³-hoz. -/
theorem accumulate_outside {p : ℝ} (hp1 : 1 < p) (hp : p ^ 3 = p + 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ, Odd y ∧ ∃ t : ℝ, -1 / p ^ 3 - δ < t ∧ t < -1 / p ^ 3 ∧
      K t 1 y 2 = K t 3 y 3 := by
  obtain ⟨ha1, ha2⟩ := plastic_band hp1 hp
  set a := -1 / p ^ 3 with ha
  have hQa : Qp a = 0 := plastic_root (by linarith) hp
  set b := a - min (δ / 2) ((a + 1 / 2) / 2) with hb
  have hm1 : min (δ / 2) ((a + 1 / 2) / 2) ≤ δ / 2 := min_le_left _ _
  have hm2 : min (δ / 2) ((a + 1 / 2) / 2) ≤ (a + 1 / 2) / 2 := min_le_right _ _
  have hm0 : 0 < min (δ / 2) ((a + 1 / 2) / 2) := lt_min (by linarith) (by linarith)
  have hba : b < a := by linarith
  have hb1 : -1 / 2 < b := by linarith
  have hbd : a - δ < b := by linarith
  have hQb : Qp b < 0 := by have := Q_strict hba; linarith
  set q := b ^ 2 with hq
  have hq0 : 0 < q := by rw [hq]; nlinarith
  have hq1 : q < 1 := by nlinarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < -Qp b / 7) hq1
  refine ⟨2 * n + 1, ⟨n, rfl⟩, ?_⟩
  -- G(b) < 0 < G(a)
  have hGa : 0 < Gf (2 * n + 1) a := by
    unfold Gf; rw [hQa]
    have e : a ^ (2 * n + 1 + 2) = a * (a ^ 2) ^ (n + 1) := by rw [← pow_mul]; ring_nf
    have hneg : a ^ (2 * n + 1 + 2) < 0 := by
      rw [e]; exact mul_neg_of_neg_of_pos ha2 (by positivity)
    have := (Qs_bounds ha1 ha2).1
    nlinarith [mul_neg_of_neg_of_pos hneg this]
  have hGb : Gf (2 * n + 1) b < 0 := by
    unfold Gf
    have e : b ^ (2 * n + 1 + 2) = b * q ^ (n + 1) := by rw [hq, ← pow_mul]; ring_nf
    have hb0 : b < 0 := by linarith
    obtain ⟨hs0, hs7⟩ := Qs_bounds hb1 hb0
    have hle : q ^ (n + 1) ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hqn : 0 < q ^ (n + 1) := by positivity
    have hbabs : -b < 1 := by linarith
    -- |b · q^(n+1) · Q*(b)| ≤ q^n · 7
    have h1 : -(b * q ^ (n + 1) * Qs b) ≤ q ^ n * 7 := by
      have : -(b * q ^ (n + 1) * Qs b) = (-b) * (q ^ (n + 1) * Qs b) := by ring
      rw [this]
      have h2 : q ^ (n + 1) * Qs b ≤ q ^ n * 7 := mul_le_mul hle hs7 hs0.le (by positivity)
      have h3 : 0 ≤ q ^ (n + 1) * Qs b := by positivity
      nlinarith
    rw [e]; nlinarith
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := intermediate_value_Icc hba.le (Gf_cont (2 * n + 1) _)
    (⟨hGb.le, hGa.le⟩ : (0 : ℝ) ∈ Set.Icc (Gf (2 * n + 1) b) (Gf (2 * n + 1) a))
  have hbt : b < t := by
    rcases eq_or_lt_of_le h1 with e | e
    · rw [← e] at ht; linarith
    · exact e
  have hta : t < a := by
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e] at ht; linarith
    · exact e
  have ht0 : t ≠ 0 := by intro h; linarith
  have htabs : |t| < 1 := by rw [abs_lt]; constructor <;> linarith
  refine ⟨t, by linarith, hta, ?_⟩
  rw [family_collision_iff htabs ht0 (by omega)]
  unfold Gf at ht; linarith

/-- 4a. A hétszög: t³·(w³ + w² − 2w − 1) = P(t), w = t + 1/t + 1. -/
theorem hept_cubic {t : ℝ} (ht0 : t ≠ 0) (hP : Ph t = 0) :
    (t + 1 / t + 1) ^ 3 + (t + 1 / t + 1) ^ 2 - 2 * (t + 1 / t + 1) - 1 = 0 := by
  have e : t ^ 3 * ((t + 1 / t + 1) ^ 3 + (t + 1 / t + 1) ^ 2 - 2 * (t + 1 / t + 1) - 1) = Ph t := by
    unfold Ph; field_simp; ring
  rw [hP] at e
  rcases mul_eq_zero.mp e with h | h
  · exact absurd h (pow_ne_zero _ ht0)
  · exact h

/-- 4b. A közös érték: K(t; 1, 2, 2) = w² − 2 (= 2cos(2π/7), ha w = 2cos(6π/7)). -/
theorem hept_value {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) (hP : Ph t = 0) :
    K t 1 2 2 = (t + 1 / t + 1) ^ 2 - 2 := by
  have d2 := (pos_one_sub_pow ht (n := 2) (by omega)).ne'
  have d5 := (pos_one_sub_pow ht (n := 1 + 2 + 2) (by omega)).ne'
  have e : K t 1 2 2 - ((t + 1 / t + 1) ^ 2 - 2) =
      -(t ^ 2 - t + 1) * Ph t * (1 - t) / (t ^ 2 * (1 - t ^ (1 + 2 + 2))) := by
    unfold K Ph
    field_simp
    ring
  rw [hP, mul_zero, zero_mul, zero_div] at e
  linarith

end KettosviszonyAblak
