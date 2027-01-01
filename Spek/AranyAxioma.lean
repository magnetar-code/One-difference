/-
  AranyAxioma.lean
  Miért ad egy aranylépés egy pontot?

  Az axióma és a válasz Molnár Gáboré (2026-12-26): alapvetően nem számok vannak, hanem arányok; és azért ad egy
  lépés egy pontot, „mert ez az első lehetséges művelet”, „mert nincs más, amivel dolgozhasson a természet”.
  Itt az áll, hogy ebből mi következik. Hogy a természet valóban az elsőt választja, az axióma, nem tétel.
  Az első főtétel (δS = 2π·δK) külső fizikai bemenet.
  Levezetés és formalizálás: Opus (Claude, Anthropic).
-/
import Spek.TermikusFordulat

namespace Arany

open Real Filter Topology

/-! ### 1. Ha csak arányok vannak, a mérték logaritmus -/

/-- **Az arányok egyetlen összeadódó, növekvő mértéke a logaritmus**, egy szabad egységgel. -/
theorem ratio_measure {S : ℝ → ℝ} (mul : ∀ x y, 0 < x → 0 < y → S (x * y) = S x + S y)
    (mono : ∀ x y, 0 < x → x ≤ y → S x ≤ S y) {x : ℝ} (hx : 0 < x) : S x = S (exp 1) * log x := by
  set g : ℝ → ℝ := fun t => S (exp t) with hg
  have add : ∀ s t, g (s + t) = g s + g t := fun s t => by
    simp only [hg, exp_add]; exact mul _ _ (exp_pos _) (exp_pos _)
  have mg : Monotone g := fun s t h => mono _ _ (exp_pos _) (exp_le_exp.mpr h)
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g add
  have z : ∀ n : ℤ, g n = n * g 1 := fun n => by
    have := map_zsmul G n (1 : ℝ)
    simpa [G] using this
  have nn : ∀ (n : ℕ) (t : ℝ), g (n * t) = n * g t := fun n t => by
    have := map_nsmul G n t
    simpa [G] using this
  have g1 : 0 ≤ g 1 := by
    have h0 : g 0 = 0 := map_zero G
    rw [← h0]; exact mg zero_le_one
  have key : ∀ t, g t = g 1 * t := by
    intro t
    by_contra hne
    have pos : 0 < |g t - g 1 * t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g t - g 1 * t|)
    rw [div_lt_iff₀ pos] at hn
    have a := mg (Int.floor_le ((n : ℝ) * t))
    have b := mg (Int.lt_floor_add_one ((n : ℝ) * t)).le
    have c : g ((⌊(n : ℝ) * t⌋ : ℝ) + 1) = g (⌊(n : ℝ) * t⌋ : ℝ) + g 1 := add _ _
    rw [c, z, nn] at b
    rw [z, nn] at a
    have f1 := mul_le_mul_of_nonneg_right (Int.floor_le ((n : ℝ) * t)) g1
    have f2 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one ((n : ℝ) * t)).le g1
    have : |(n : ℝ) * (g t - g 1 * t)| ≤ g 1 := by rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul, Nat.abs_cast] at this
    linarith
  have := key (log x)
  simp only [hg, exp_log hx] at this
  exact this

/-! ### 2. Lépés és pont: két arány -/

/-- Egy pont ennyi boost-energiát visz: az első főtétel, δS = 2π·δK, ahol δS = ln d. -/
noncomputable def pontK (d : ℝ) : ℝ := log d / (2 * π)

/-- Ennyi pont jut egységnyi K-ra: 2π/ln d, a „lépés = pont” feltevés nélkül. -/
theorem points_per_K (d : ℝ) : 1 / pontK d = Termikus.lepes d := by
  unfold pontK Termikus.lepes; rw [one_div_div]

/-- **Egy lépés pontosan akkor ad egy pontot, ha a két arány ugyanaz.** -/
theorem step_is_point_iff {b d : ℝ} (hb : 1 < b) (hd : 1 < d) :
    Termikus.lepes b = 1 / pontK d ↔ b = d := by
  rw [points_per_K]
  unfold Termikus.lepes
  have lb := log_pos hb
  have ld := log_pos hd
  have hp : 2 * π ≠ 0 := by have := pi_pos; positivity
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [div_eq_div_iff lb.ne' ld.ne'] at h
  exact log_injOn_pos (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (mul_left_cancel₀ hp h).symm

/-- **Mértékegység nélkül:** T = κ/2π mellett két szomszédos vonal termikus súlyának aránya 1/b. -/
theorem neighbour_ratio {b κ : ℝ} (hb : 1 < b) (hκ : 0 < κ) :
    exp (-(κ * (4 * log b) / (8 * π)) / (κ / (2 * π))) = 1 / b := by
  have hp := pi_pos
  rw [Termikus.line_frequency, neg_div, mul_div_cancel_left₀ _ (by positivity), exp_neg,
    exp_log (by linarith), one_div]

/-! ### 3. Az első lehetséges művelet -/

/-- A lépések lehetséges arányai: egész, kéttagú, megfordítható szabály növekedése. -/
def Lepesek : Set ℝ := {b | 1 < b ∧ ∃ m e : ℤ, (e = 1 ∨ e = -1) ∧ b ^ 2 = m * b + e}

/-- **Az első lépés a φ.** -/
theorem first_step : IsLeast Lepesek goldenRatio := by
  constructor
  · exact ⟨one_lt_goldenRatio, 1, 1, Or.inl rfl, by push_cast; linarith [goldenRatio_sq]⟩
  · rintro b ⟨h1, m, e, he, h⟩
    have g := goldenRatio_sq
    have g1 := one_lt_goldenRatio
    have g2 := goldenRatio_lt_two
    rcases he with rfl | rfl
    · have m1 : (1 : ℤ) ≤ m := by
        by_contra hc
        have : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
        push_cast at h; nlinarith
      have : (1 : ℝ) ≤ m := by exact_mod_cast m1
      push_cast at h
      by_contra hc
      push Not at hc
      nlinarith
    · have m3 : (3 : ℤ) ≤ m := by
        by_contra hc
        have : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
        push_cast at h; nlinarith [sq_nonneg (b - 1), mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]
      have : (3 : ℝ) ≤ m := by exact_mod_cast m3
      push_cast at h
      by_contra hc
      push Not at hc
      nlinarith

/-- A J/2 spinű pont kvantumdimenziója a k szinten. -/
noncomputable def qd (k J : ℕ) : ℝ := sin ((J + 1) * (π / (k + 2))) / sin (π / (k + 2))

/-- A pontok lehetséges arányai: 1-nél nagyobb kvantumdimenzió, amelynek a reciproka is algebrai egész.
Ez a „semmi nem vész el” feltétele: megfordítható egész szabály növekedése mindig ilyen. -/
def Pontok : Set ℝ := {d | 1 < d ∧ IsIntegral ℤ d⁻¹ ∧ ∃ k J : ℕ, 1 ≤ k ∧ J ≤ k ∧ d = qd k J}

lemma th_pos (k : ℕ) : 0 < π / ((k : ℝ) + 2) := by have := pi_pos; positivity

lemma s_pos (k : ℕ) : 0 < sin (π / ((k : ℝ) + 2)) := by
  refine sin_pos_of_pos_of_lt_pi (th_pos k) ?_
  rw [div_lt_iff₀ (by positivity)]
  have := pi_pos
  have : (0 : ℝ) ≤ k := by positivity
  nlinarith

lemma qd_zero (k : ℕ) : qd k 0 = 1 := by
  unfold qd; rw [Nat.cast_zero, zero_add, one_mul, div_self (s_pos k).ne']

lemma qd_top (k : ℕ) : qd k k = 1 := by
  unfold qd
  have : ((k : ℝ) + 1) * (π / (k + 2)) = π - π / (k + 2) := by field_simp; ring
  rw [this, sin_pi_sub, div_self (s_pos k).ne']

lemma qd_one (k : ℕ) : qd k 1 = 2 * cos (π / (k + 2)) := by
  unfold qd
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, sin_two_mul, mul_assoc, mul_comm (sin _), ← mul_assoc,
    mul_div_cancel_right₀ _ (s_pos k).ne']

lemma qd_ge {k J : ℕ} (h1 : 1 ≤ J) (h2 : J + 1 ≤ k) : qd k 1 ≤ qd k J := by
  unfold qd
  refine div_le_div_of_nonneg_right ?_ (s_pos k).le
  have t := th_pos k
  have e : ((k : ℝ) + 2) * (π / (k + 2)) = π := by field_simp
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast h1
  have j2 : (J : ℝ) + 1 ≤ k := by exact_mod_cast h2
  rw [← sub_nonneg, sin_sub_sin]
  set θ := π / ((k : ℝ) + 2)
  push_cast
  have a : 0 ≤ sin (((J + 1) * θ - (1 + 1) * θ) / 2) := by
    apply sin_nonneg_of_nonneg_of_le_pi <;> nlinarith
  have b : 0 ≤ cos (((J + 1) * θ + (1 + 1) * θ) / 2) := by
    apply cos_nonneg_of_mem_Icc
    constructor <;> nlinarith
  positivity

lemma half_not_unit : ¬ IsIntegral ℤ (√2)⁻¹ := by
  intro h
  have h2 := h.pow 2
  rw [inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have e : ((2 : ℝ)⁻¹) = algebraMap ℚ ℝ (2⁻¹) := by simp
  rw [e, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at h2
  obtain ⟨y, hy⟩ := h2
  have : (2 * y : ℚ) = 1 := by simp at hy; rw [hy]; norm_num
  have : 2 * y = 1 := by exact_mod_cast this
  omega

/-- **Az első pont is a φ.** A φ alatt csak a √2 van (k = 2), de az nem fordítható meg. -/
theorem first_point : IsLeast Pontok goldenRatio := by
  constructor
  · refine ⟨one_lt_goldenRatio, ?_, 3, 1, by norm_num, by norm_num, ?_⟩
    · refine ⟨Polynomial.X ^ 2 + Polynomial.X - 1, by monicity!, ?_⟩
      have e : goldenRatio⁻¹ = goldenRatio - 1 :=
        inv_eq_of_mul_eq_one_right (by linarith [goldenRatio_sq, sq goldenRatio, mul_sub goldenRatio goldenRatio 1])
      have g := goldenRatio_sq
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, e]
      linear_combination g
    · rw [qd_one, ← Horizont.dimHalf_three]; rfl
  · rintro d ⟨h1, hu, k, J, hk, hJ, rfl⟩
    have J1 : 1 ≤ J := by
      by_contra hc
      have : J = 0 := by omega
      rw [this, qd_zero] at h1; exact lt_irrefl _ h1
    have J2 : J + 1 ≤ k := by
      by_contra hc
      have : J = k := by omega
      rw [this, qd_top] at h1; exact lt_irrefl _ h1
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · have k2 : k = 2 := by omega
      have j1 : J = 1 := by omega
      subst k2 j1
      exfalso
      apply half_not_unit
      have : qd 2 1 = √2 := by
        rw [qd_one, show π / ((2 : ℕ) + 2 : ℝ) = π / 4 by norm_num, cos_pi_div_four]; ring
      rwa [this] at hu
    · refine le_trans ?_ (qd_ge J1 J2)
      rw [← Horizont.dimHalf_three, qd_one]
      unfold Horizont.dimHalf
      have k3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
      have hp := pi_pos
      have : cos (π / ((3 : ℕ) + 2 : ℝ)) ≤ cos (π / (k + 2)) := by
        apply cos_le_cos_of_nonneg_of_le_pi (th_pos k).le
        · rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
        · push_cast; exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
      linarith

/-- **Gábor válasza tételként.** Ha a lépés is, a pont is a maga körében az első lehetséges művelet, akkor a
kettő ugyanaz az arány, a φ, és ezért egy lépés pontosan egy pontot ad. -/
theorem first_operation {b d : ℝ} (hb : IsLeast Lepesek b) (hd : IsLeast Pontok d) :
    b = goldenRatio ∧ d = goldenRatio ∧ Termikus.lepes b = 1 / pontK d := by
  have e1 := hb.unique first_step
  have e2 := hd.unique first_point
  refine ⟨e1, e2, (step_is_point_iff hb.1.1 hd.1.1).mpr (e1.trans e2.symm)⟩

/-- Ezért a legkisebb lehetséges pontterület 4·ln φ. -/
theorem least_area {d : ℝ} (hd : d ∈ Pontok) : 4 * log goldenRatio ≤ 4 * log d := by
  have := log_le_log goldenRatio_pos (first_point.2 hd)
  linarith

end Arany

#print axioms Arany.ratio_measure
#print axioms Arany.points_per_K
#print axioms Arany.step_is_point_iff
#print axioms Arany.neighbour_ratio
#print axioms Arany.first_step
#print axioms Arany.first_point
#print axioms Arany.first_operation
#print axioms Arany.least_area
