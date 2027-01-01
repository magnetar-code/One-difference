/-
  IdotengelyVegpont.lean
  Az idő-tengely maradékának alsó végpontja egyértelműen azonosítja a fémes család tagját.

  A maradék: R(a, v) = D(a, v) − 2·log_β v, β = β(a). Lo a = a torlódási értékek legkisebbike.
     a = 1:  log_φ 5 − 6          (kisebb, mint −2)
     a = 2:  log_β 2 − 2          (−2 és −1 között)
     a = 3:  log_β (13/4) − 1     (−1 és 0 között)
     a ≥ 4:  2·log_β (1 + β⁻²)    (pozitív, a-ban szigorúan csökken, 0-hoz tart)
  Ebből `Lo_injective`: különböző a-hoz különböző alsó végpont tartozik.
  `right_ruler`: a maradék csak a saját β-jával mérve korlátos.
  Az állítás Dotti (OpenAI) és Opus (Anthropic) 2026-12-26-i beszélgetéséből, Molnár Gábor kérésére.
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”. Formalizálás: Opus (Anthropic).
-/
import Spek.IdotengelyCsalad

namespace IdoCsalad

open Real Filter Topology Set

/-- A maradék torlódási értékeinek halmaza. -/
def Cl (a : ℕ) : Set ℝ :=
  {y | MapClusterPt y atTop (fun v : ℕ => (Dn a v : ℝ) - 2 * logb (bet a) v)}

/-- Az alsó végpont. -/
noncomputable def Lo (a : ℕ) : ℝ := sInf (Cl a)

lemma bet_strictMono : StrictMono bet := by
  intro a b h
  have h' : (a : ℝ) < b := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have : Δ a ≤ Δ b := Real.sqrt_le_sqrt (by nlinarith)
  unfold bet; linarith

lemma le_bet (a : ℕ) : (a : ℝ) ≤ bet a := by
  have h := a_of_bet a
  have := inv_pos.mpr (bet_pos a); linarith

/-- Δ = β + 1/β. -/
lemma Δ_eq (a : ℕ) : Δ a = bet a + (bet a)⁻¹ := by
  have h := a_of_bet a
  have : bet a = (a + Δ a) / 2 := rfl
  linarith

theorem Lo_one : Lo 1 = logb goldenRatio 5 - 6 := by
  have e : Cl 1 = Icc (2 * logb goldenRatio (√5) - 5 - 1)
      (2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2) := by
    rw [← fib_cluster]; unfold Cl; simp only [Dn_one, bet_one]
  have h5 : 2 * logb goldenRatio (√5) = logb goldenRatio 5 := by
    have : (5 : ℝ) = √5 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    conv_rhs => rw [this, Real.logb_pow]
    push_cast; ring
  have gap := Idotengely.two_limits_gap
  unfold Lo
  rw [e, csInf_Icc (by linarith [gap.1, gap.2]), h5]; ring

lemma Lo_gen {a : ℕ} (ha : 2 ≤ a) {A B : ℝ}
    (hA : A = 2 * logb (bet a) (Δ a) - (if a = 2 then 2 else 1))
    (hB : B = A + 1 - 2 * logb (bet a) 2) : Lo a = min A B - 1 := by
  unfold Lo Cl
  rw [metallic_cluster ha hA hB]
  exact csInf_Icc (by linarith [min_le_left A B, le_max_left A B])

theorem Lo_two : Lo 2 = logb (bet 2) 2 - 2 := by
  have hb : 1 < bet 2 := bet_gt_one (by norm_num)
  have hΔ : Δ 2 ^ 2 = 2 ^ 3 := by rw [Δ_sq]; norm_num
  have h1 : 2 * logb (bet 2) (Δ 2) = 3 * logb (bet 2) 2 := by
    have := congrArg (logb (bet 2)) hΔ
    rw [Real.logb_pow, Real.logb_pow] at this; exact_mod_cast this
  -- β < 4, ezért 1 < 2·log_β 2
  have h4 : bet 2 < 4 := by
    have hs := bet_sq 2; have := bet_pos 2; push_cast at hs; nlinarith
  have h2 : 1 < 2 * logb (bet 2) 2 := by
    have : logb (bet 2) 4 = 2 * logb (bet 2) 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]; push_cast; ring
    rw [← this, Real.lt_logb_iff_rpow_lt hb (by norm_num), Real.rpow_one]; exact h4
  rw [Lo_gen le_rfl rfl rfl, ite_eq_left rfl, h1, min_eq_right (by linarith)]; ring

theorem Lo_three : Lo 3 = logb (bet 3) (13 / 4) - 1 := by
  have hb : 1 < bet 3 := bet_gt_one (by norm_num)
  have hΔ : Δ 3 ^ 2 = 13 := by rw [Δ_sq]; norm_num
  have h1 : 2 * logb (bet 3) (Δ 3) = logb (bet 3) 13 := by
    rw [← hΔ, Real.logb_pow]; push_cast; ring
  have e4 : logb (bet 3) 4 = 2 * logb (bet 3) 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]; push_cast; ring
  have h4 : bet 3 < 4 := by
    have hs := bet_sq 3; have := bet_pos 3; push_cast at hs; nlinarith
  have h2 : 1 < 2 * logb (bet 3) 2 := by
    rw [← e4, Real.lt_logb_iff_rpow_lt hb (by norm_num), Real.rpow_one]; exact h4
  rw [Lo_gen (by norm_num) rfl rfl, ite_eq_right (by norm_num), h1, min_eq_right (by linarith),
    Real.logb_div (by norm_num) (by norm_num), e4]; ring

theorem Lo_ge4 {a : ℕ} (ha : 4 ≤ a) : Lo a = 2 * logb (bet a) (1 + (bet a ^ 2)⁻¹) := by
  have hb : 1 < bet a := bet_gt_one (by omega)
  have p := bet_pos a
  have h4 : 4 ≤ bet a := le_trans (by exact_mod_cast ha) (le_bet a)
  have e4 : logb (bet a) 4 = 2 * logb (bet a) 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]; push_cast; ring
  have h2 : 2 * logb (bet a) 2 ≤ 1 := by
    rw [← e4, Real.logb_le_iff_le_rpow hb (by norm_num), Real.rpow_one]; exact h4
  have hΔ : Δ a = bet a * (1 + (bet a ^ 2)⁻¹) := by
    rw [Δ_eq]; field_simp
  have q : (0 : ℝ) < 1 + (bet a ^ 2)⁻¹ := by positivity
  rw [Lo_gen (by omega) rfl rfl, ite_eq_right (by omega), min_eq_left (by linarith), hΔ,
    Real.logb_mul p.ne' q.ne', Real.logb_self_eq_one hb]; ring

/-! ### A négy sáv -/

theorem Lo_one_lt : Lo 1 < -2 := by
  have g := one_lt_goldenRatio
  have : logb goldenRatio 5 < 4 := by
    rw [Real.logb_lt_iff_lt_rpow g (by norm_num)]
    have e : goldenRatio ^ (4 : ℝ) = 3 * goldenRatio + 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linear_combination (goldenRatio ^ 2 + goldenRatio + 2) * goldenRatio_sq
    rw [e]; linarith
  rw [Lo_one]; linarith

theorem Lo_two_mem : -2 < Lo 2 ∧ Lo 2 < -1 := by
  have hb : 1 < bet 2 := bet_gt_one (by norm_num)
  have h1 : 0 < logb (bet 2) 2 := Real.logb_pos hb (by norm_num)
  have h2 : logb (bet 2) 2 < 1 := by
    rw [Real.logb_lt_iff_lt_rpow hb (by norm_num), Real.rpow_one]; exact two_lt_bet le_rfl
  rw [Lo_two]; constructor <;> linarith

theorem Lo_three_mem : -1 < Lo 3 ∧ Lo 3 < 0 := by
  have hb : 1 < bet 3 := bet_gt_one (by norm_num)
  have h1 : 0 < logb (bet 3) (13 / 4) := Real.logb_pos hb (by norm_num)
  have h2 : logb (bet 3) (13 / 4) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow hb (by norm_num), Real.rpow_one]
    have hs := bet_sq 3; have := bet_pos 3; push_cast at hs; nlinarith
  rw [Lo_three]; constructor <;> linarith

lemma Lo_ge4_eq {a : ℕ} (ha : 4 ≤ a) :
    Lo a = 2 * (Real.log (1 + (bet a ^ 2)⁻¹) / Real.log (bet a)) := Lo_ge4 ha

theorem Lo_pos {a : ℕ} (ha : 4 ≤ a) : 0 < Lo a := by
  have p := bet_pos a
  have : (0 : ℝ) < (bet a ^ 2)⁻¹ := by positivity
  rw [Lo_ge4 ha]
  exact mul_pos two_pos (Real.logb_pos (bet_gt_one (by omega)) (by linarith))

/-- a ≥ 4-re az alsó végpont szigorúan csökken. -/
theorem Lo_anti {a b : ℕ} (ha : 4 ≤ a) (h : a < b) : Lo b < Lo a := by
  have pa := bet_pos a
  have hab := bet_strictMono h
  have la : 0 < Real.log (bet a) := Real.log_pos (bet_gt_one (by omega))
  have lab : Real.log (bet a) < Real.log (bet b) := Real.log_lt_log pa hab
  have inv : (bet b ^ 2)⁻¹ < (bet a ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ hab pa.le two_ne_zero)
  have pb : (0 : ℝ) < (bet b ^ 2)⁻¹ := by have := bet_pos b; positivity
  have n1 : Real.log (1 + (bet b ^ 2)⁻¹) < Real.log (1 + (bet a ^ 2)⁻¹) :=
    Real.log_lt_log (by linarith) (by linarith)
  have n0 : 0 < Real.log (1 + (bet a ^ 2)⁻¹) := Real.log_pos (by linarith)
  rw [Lo_ge4_eq ha, Lo_ge4_eq (by omega : 4 ≤ b)]
  have := div_lt_div₀ n1 lab.le n0.le la
  linarith

/-- Az alsó végpont a → ∞ esetén 0-hoz tart. -/
theorem Lo_tendsto : Tendsto Lo atTop (𝓝 0) := by
  have h0 : Tendsto (fun a : ℕ => 2 / (a : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_ge_atTop 4] with a ha using (Lo_pos ha).le
  · filter_upwards [eventually_ge_atTop 4] with a ha
    have p := bet_pos a
    have a4 : (4 : ℝ) ≤ a := by exact_mod_cast ha
    have hb := le_bet a
    have l1 : 1 ≤ Real.log (bet a) := by
      rw [Real.le_log_iff_exp_le p]; linarith [Real.exp_one_lt_d9]
    have q : (0 : ℝ) < (bet a ^ 2)⁻¹ := by positivity
    have n : Real.log (1 + (bet a ^ 2)⁻¹) ≤ (bet a ^ 2)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + (bet a ^ 2)⁻¹); linarith
    have i : (bet a ^ 2)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ (by linarith) (by nlinarith)
    have d : Real.log (1 + (bet a ^ 2)⁻¹) / Real.log (bet a) ≤ (bet a ^ 2)⁻¹ :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have e : 2 / (a : ℝ) = 2 * (a : ℝ)⁻¹ := div_eq_mul_inv _ _
    rw [Lo_ge4_eq ha, e]; linarith

/-- **Az alsó végpont egyértelműen megadja a család tagját.** -/
theorem Lo_injective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Lo a = Lo b) : a = b := by
  have key : ∀ x y : ℕ, 1 ≤ x → x < y → Lo x ≠ Lo y := by
    intro x y hx hxy e
    have o1 := Lo_one_lt
    have o2 := Lo_two_mem
    have o3 := Lo_three_mem
    rcases Nat.lt_or_ge x 4 with h4 | h4
    · rcases Nat.lt_or_ge y 4 with k4 | k4
      · interval_cases x <;> interval_cases y <;> linarith [o1, o2.1, o2.2, o3.1, o3.2]
      · have p := Lo_pos k4
        interval_cases x <;> linarith [o1, o2.1, o2.2, o3.1, o3.2]
    · linarith [Lo_anti h4 hxy]
  rcases lt_trichotomy a b with l | l | l
  · exact absurd h (key a b ha l)
  · exact l
  · exact absurd h.symm (key b a hb l)

/-- **A jó vonalzó:** az a-hoz tartozó lemaradás a b-hez tartozó logaritmussal mérve csak akkor
marad korlátos, ha a = b. -/
theorem right_ruler {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ}
    (h : ∀ᶠ v : ℕ in atTop, |(Dn a v : ℝ) - 2 * logb (bet b) v| ≤ C) : a = b :=
  rate_injective ha hb (lim_of_bdd (bet_gt_one hb) h) (lag_family hb)

end IdoCsalad

#print axioms IdoCsalad.Lo_one
#print axioms IdoCsalad.Lo_two
#print axioms IdoCsalad.Lo_three
#print axioms IdoCsalad.Lo_ge4
#print axioms IdoCsalad.Lo_anti
#print axioms IdoCsalad.Lo_tendsto
#print axioms IdoCsalad.Lo_injective
#print axioms IdoCsalad.right_ruler
