/-
  IdotengelyLogaritmus.lean
  A Molnár-diagram idő-tengelyének logaritmikus lemaradása.

  H(v) = a kimaradó számok (sem F, sem 2F) száma v-ig; D(v) = v − H(v) a lemaradás.

  I. rész: a zárt alak, H(v) = v − 2m + 5 − [v ≥ 2F(m−1)]. A 2026-12-13-i `EgysegTetel.lean`
     XIV. részének átvétele, hogy a fájl önálló legyen.
  II. rész (új, 2026-12-25; Dotti (OpenAI) jegyzetének C pontja nyomán):
     `lag_log_bounds`   2·log_φ v − 5 < D(v) ≤ 2·log_φ v   (v ≥ 3)
     `lag_div_log`      D(v)/ln v → 2/ln φ
     `lag_atTop`        D(v) → ∞
     `H_div`            H(v)/v → 1
     `lag_no_limit`     D(v) − 2·log_φ v nem konvergál: a kör (F) és a visszhang (2F) mentén
                        két különböző határértéke van, a különbségük log_φ(φ³/4).
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”. Formalizálás: Opus (Anthropic).
-/
import Mathlib

namespace Idotengely

open Nat Real

/-! ## I. A zárt alak (átvétel) -/

/-- Kimaradó szám: sem Fibonacci-szám, sem egy Fibonacci-szám kétszerese. -/
def Kimarado (v : ℕ) : Prop := (∀ m, fib m ≠ v) ∧ (∀ m, 2 * fib m ≠ v)

section Kimaradok
open Classical

/-- A v-nél kisebb kimaradó számok száma. -/
noncomputable def Kc (N : ℕ) : ℕ := ((Finset.range N).filter Kimarado).card

/-- Az idő-tengely magassága: a v-ig terjedő kimaradó számok száma. -/
noncomputable def Hc (v : ℕ) : ℕ := Kc (v + 1)

lemma Kc_add (a b : ℕ) (h : a ≤ b) :
    Kc b = Kc a + ((Finset.Ico a b).filter Kimarado).card := by
  unfold Kc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) h, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 a b)

/-- Az m = t+4-edik fordulaton csak a Fibonacci-szám és a kettőzés nem kimaradó. -/
lemma turn_nonK (t u : ℕ) (h1 : fib (t + 4) ≤ u) (h2 : u < fib (t + 5)) :
    ¬ Kimarado u ↔ u = fib (t + 4) ∨ u = 2 * fib (t + 3) := by
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  have l34 : fib (t + 3) < fib (t + 4) := Nat.fib_lt_fib_succ (by omega)
  constructor
  · intro hK
    rw [Kimarado, not_and_or] at hK
    push Not at hK
    rcases hK with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rcases Nat.lt_or_ge m (t + 4) with h | h
      · have := Nat.fib_mono (show m ≤ t + 3 by omega); omega
      · rcases Nat.lt_or_ge m (t + 5) with h' | h'
        · have hm' : m = t + 4 := by omega
          subst hm'; omega
        · have := Nat.fib_mono h'; omega
    · right
      rcases Nat.lt_or_ge m (t + 3) with h | h
      · have := Nat.fib_mono (show m ≤ t + 2 by omega); omega
      · rcases Nat.lt_or_ge m (t + 4) with h' | h'
        · have hm' : m = t + 3 := by omega
          subst hm'; omega
        · have := Nat.fib_mono h'; omega
  · rintro (rfl | rfl)
    · exact fun hK => hK.1 (t + 4) rfl
    · exact fun hK => hK.2 (t + 3) rfl

/-- Egy fordulat eleje: [F(m), v] kimaradó számai (m = t + 4, v a fordulaton). -/
lemma turn_count (t v : ℕ) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5)) :
    ((Finset.Ico (fib (t + 4)) (v + 1)).filter Kimarado).card + 1 +
      (if 2 * fib (t + 3) ≤ v then 1 else 0) + fib (t + 4) = v + 1 := by
  have hset : (Finset.Ico (fib (t + 4)) (v + 1)).filter Kimarado =
      ((Finset.Ico (fib (t + 4)) (v + 1)).erase (fib (t + 4))).erase (2 * fib (t + 3)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, hK⟩
      have hnot : ¬ (u = fib (t + 4) ∨ u = 2 * fib (t + 3)) := fun h =>
        ((turn_nonK t u hu1 (by omega)).mpr h) hK
      push Not at hnot
      exact ⟨hnot.2, hnot.1, hu1, hu2⟩
    · rintro ⟨hq, hp, hu1, hu2⟩
      refine ⟨⟨hu1, hu2⟩, ?_⟩
      by_contra hK
      rcases (turn_nonK t u hu1 (by omega)).mp hK with h | h
      · exact hp h
      · exact hq h
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  rw [hset, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite, Nat.card_Ico]
  simp only [Finset.mem_erase, Finset.mem_Ico]
  split_ifs <;> omega

/-- **Fordulatonként F(m−1) − 2 kimaradó szám** (m = t + 4 ≥ 4). -/
theorem turn_lift (t : ℕ) :
    ((Finset.Ico (fib (t + 4)) (fib (t + 5))).filter Kimarado).card + 2 = fib (t + 3) := by
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  have p2 : 0 < fib (t + 2) := Nat.fib_pos.mpr (by omega)
  have hc := turn_count t (fib (t + 5) - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hc
  split_ifs at hc <;> omega

/-- Kc(F(m)) = F(m) − 2m + 5 (m = t + 4). -/
theorem Kc_fib : ∀ t : ℕ, Kc (fib (t + 4)) + 2 * t + 3 = fib (t + 4)
  | 0 => by
    have f4 : fib 4 = 3 := by decide
    have h0 : Kc (fib 4) = 0 := by
      unfold Kc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      rw [Finset.mem_range, f4] at hu
      interval_cases u
      · exact fun h => h.1 0 rfl
      · exact fun h => h.1 1 rfl
      · exact fun h => h.1 3 rfl
    show Kc (fib 4) + 2 * 0 + 3 = fib 4
    rw [h0, f4]
  | (t + 1) => by
    have ih := Kc_fib t
    have hadd := Kc_add (fib (t + 4)) (fib (t + 5)) (Nat.fib_mono (by omega))
    have hl := turn_lift t
    have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
    show Kc (fib (t + 5)) + 2 * (t + 1) + 3 = fib (t + 5)
    omega

/-- **A kimaradó számok zárt alakja.** Ha v az m = t+4-edik fordulaton áll:
H(v) = v − 2m + 5 − [v ≥ 2F(m−1)]. -/
theorem Hc_closed (t v : ℕ) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5)) :
    Hc v + 2 * (t + 4) + (if 2 * fib (t + 3) ≤ v then 1 else 0) = v + 5 := by
  unfold Hc
  have hk := Kc_add (fib (t + 4)) (v + 1) (by omega)
  have hb := Kc_fib t
  have hc := turn_count t v h1 h2
  split_ifs at hc ⊢ <;> omega

end Kimaradok

/-! ## II. A logaritmikus lemaradás (új) -/

/-- A lemaradás: D(v) = v − H(v). -/
noncomputable def D (v : ℕ) : ℝ := (v : ℝ) - Hc v

/-- Dotti alakja: D(v) = 2m − 5 + [v ≥ 2F(m−1)], m = t + 4. -/
theorem D_closed (t v : ℕ) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5)) :
    D v = 2 * (t + 4 : ℝ) - 5 + (if 2 * fib (t + 3) ≤ v then 1 else 0) := by
  have h := Hc_closed t v h1 h2
  have h' : (Hc v : ℝ) + 2 * (t + 4) + (if 2 * fib (t + 3) ≤ v then 1 else 0) = v + 5 := by
    exact_mod_cast h
  unfold D; linarith

/-- Minden v ≥ 3 pontosan egy m ≥ 4 fordulaton áll. -/
lemma exists_turn (v : ℕ) (hv : 3 ≤ v) : ∃ t, fib (t + 4) ≤ v ∧ v < fib (t + 5) := by
  have hex : ∃ n, v < fib (n + 5) := ⟨v, by
    have := Nat.le_fib_add_one (v + 5); omega⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hp
  · rw [h0]; simpa [show fib 4 = 3 by decide] using hv
  · have := Nat.find_min hex (Nat.sub_lt hp one_pos)
    rw [show Nat.find hex - 1 + 5 = Nat.find hex + 4 by omega] at this
    exact not_lt.mp this

lemma pow_le_fib : ∀ n : ℕ, goldenRatio ^ n ≤ fib (n + 2) ∧ goldenRatio ^ (n + 1) ≤ fib (n + 3)
  | 0 => by
    have h := goldenRatio_lt_two
    have e2 : fib (0 + 2) = 1 := by decide
    have e3 : fib (0 + 3) = 2 := by decide
    rw [e2, e3]; norm_num; exact h.le
  | (n + 1) => by
    obtain ⟨a, b⟩ := pow_le_fib n
    refine ⟨b, ?_⟩
    have e : (fib (n + 1 + 3) : ℝ) = fib (n + 2) + fib (n + 3) := by
      exact_mod_cast (Nat.fib_add_two : fib (n + 2 + 2) = _)
    have p : goldenRatio ^ (n + 1 + 1) = goldenRatio ^ n + goldenRatio ^ (n + 1) := by
      rw [pow_succ, pow_succ, mul_assoc, ← sq, goldenRatio_sq]; ring
    rw [e, p]; linarith

lemma fib_le_pow : ∀ n : ℕ, (fib (n + 1) : ℝ) ≤ goldenRatio ^ n ∧
    (fib (n + 2) : ℝ) ≤ goldenRatio ^ (n + 1)
  | 0 => by
    have h := one_lt_goldenRatio
    simp; exact h.le
  | (n + 1) => by
    obtain ⟨a, b⟩ := fib_le_pow n
    refine ⟨b, ?_⟩
    have e : (fib (n + 1 + 2) : ℝ) = fib (n + 1) + fib (n + 2) := by
      exact_mod_cast (Nat.fib_add_two : fib (n + 1 + 2) = _)
    have p : goldenRatio ^ (n + 1 + 1) = goldenRatio ^ n + goldenRatio ^ (n + 1) := by
      rw [pow_succ, pow_succ, mul_assoc, ← sq, goldenRatio_sq]; ring
    rw [e, p]; linarith

/-- A fordulatszám és a logaritmus: m − 2 ≤ log_φ v < m. -/
lemma turn_log (t v : ℕ) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5)) :
    (t + 2 : ℝ) ≤ logb goldenRatio v ∧ logb goldenRatio v < t + 4 := by
  have p4 : 0 < fib (t + 4) := Nat.fib_pos.mpr (by omega)
  have hv : (0 : ℝ) < v := by exact_mod_cast lt_of_lt_of_le p4 h1
  constructor
  · rw [Real.le_logb_iff_rpow_le one_lt_goldenRatio hv]
    have : ((t : ℝ) + 2) = ((t + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact (pow_le_fib (t + 2)).1.trans (by exact_mod_cast h1)
  · rw [Real.logb_lt_iff_lt_rpow one_lt_goldenRatio hv]
    have : ((t : ℝ) + 4) = ((t + 4 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact lt_of_lt_of_le (by exact_mod_cast h2) (fib_le_pow (t + 4)).1

/-- **A lemaradás logaritmikus, kiírt állandókkal:** 2·log_φ v − 5 < v − H(v) ≤ 2·log_φ v. -/
theorem lag_log_bounds (v : ℕ) (hv : 3 ≤ v) :
    2 * logb goldenRatio v - 5 < D v ∧ D v ≤ 2 * logb goldenRatio v := by
  obtain ⟨t, h1, h2⟩ := exists_turn v hv
  obtain ⟨a, b⟩ := turn_log t v h1 h2
  rw [D_closed t v h1 h2]
  split_ifs <;> constructor <;> linarith

lemma log_gold_pos : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio

lemma log_atTop : Filter.Tendsto (fun v : ℕ => Real.log v) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **D(v)/ln v → 2/ln φ.** -/
theorem lag_div_log : Filter.Tendsto (fun v : ℕ => D v / Real.log v) Filter.atTop
    (nhds (2 / Real.log goldenRatio)) := by
  have h0 : Filter.Tendsto (fun v : ℕ => 5 / Real.log v) Filter.atTop (nhds 0) :=
    log_atTop.const_div_atTop 5
  have hl : Filter.Tendsto (fun v : ℕ => 2 / Real.log goldenRatio - 5 / Real.log v)
      Filter.atTop (nhds (2 / Real.log goldenRatio)) := by
    simpa using (tendsto_const_nhds (x := 2 / Real.log goldenRatio)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [Filter.eventually_ge_atTop 3] with v hv
    have hlv : 0 < Real.log v := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
    have hg := log_gold_pos
    obtain ⟨a, b⟩ := lag_log_bounds v hv
    have e : 2 * logb goldenRatio v = 2 / Real.log goldenRatio * Real.log v := by
      unfold Real.logb; ring
    rw [e] at a b
  · rw [le_div_iff₀ hlv, sub_mul, div_mul_cancel₀ _ hlv.ne']; exact a.le
  · rw [div_le_iff₀ hlv]; exact b

/-- **A lemaradás minden korláton túlnő.** -/
theorem lag_atTop : Filter.Tendsto D Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun v : ℕ => 2 / Real.log goldenRatio * Real.log v - 5)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ (-5)
      (log_atTop.const_mul_atTop (div_pos two_pos log_gold_pos))
  refine Filter.tendsto_atTop_mono' _ ?_ h
  filter_upwards [Filter.eventually_ge_atTop 3] with v hv
  have a := (lag_log_bounds v hv).1
  have e : 2 * logb goldenRatio v = 2 / Real.log goldenRatio * Real.log v := by
    unfold Real.logb; ring
  rw [e] at a; exact a.le

/-- **Arányában mégis eltűnik: H(v)/v → 1.** -/
theorem H_div : Filter.Tendsto (fun v : ℕ => (Hc v : ℝ) / v) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun v : ℕ => Real.log v / (v : ℝ)) Filter.atTop (nhds 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using this
  have h2 := lag_div_log.mul h1
  rw [mul_zero] at h2
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  refine (Filter.tendsto_congr' ?_).mp h3
  filter_upwards [Filter.eventually_ge_atTop 3] with v hv
  have hlv : Real.log v ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < v))).ne'
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  unfold D; field_simp; ring

/-! ### A maradék nem csillapodik le: két határérték -/

/-- log_φ F(n) − n → −log_φ √5. -/
lemma log_fib : Filter.Tendsto (fun n : ℕ => logb goldenRatio (fib n) - n) Filter.atTop
    (nhds (-logb goldenRatio (√5))) := by
  have hg : (0 : ℝ) < goldenRatio := goldenRatio_pos
  have h5 : (0 : ℝ) < √5 := by positivity
  have hr : Filter.Tendsto (fun n : ℕ => (goldenConj / goldenRatio) ^ n) Filter.atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_div, abs_of_pos hg, div_lt_one hg, abs_of_neg goldenConj_neg]
    linarith [neg_one_lt_goldenConj, one_lt_goldenRatio]
  have h1 : Filter.Tendsto (fun n : ℕ => (fib n : ℝ) / goldenRatio ^ n) Filter.atTop
      (nhds (1 / √5)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).div_const (√5)
    rw [sub_zero] at this
    refine (Filter.tendsto_congr ?_).mp this
    intro n
    rw [Real.coe_fib_eq, div_pow]
    field_simp
  have h2 := h1.log (by positivity)
  have h3 := h2.div_const (Real.log goldenRatio)
  have e : Real.log (1 / √5) / Real.log goldenRatio = -logb goldenRatio (√5) := by
    unfold Real.logb; rw [one_div, Real.log_inv]; ring
  rw [e] at h3
  refine (Filter.tendsto_congr' ?_).mp h3
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hf : (fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  have hl := log_gold_pos.ne'
  rw [Real.log_div hf (pow_ne_zero _ hg.ne'), Real.log_pow]
  unfold Real.logb; field_simp

/-- A kör mentén: D(F(m)) − 2·log_φ F(m) → 2·log_φ √5 − 5 ≈ −1,655 (m = t + 4). -/
theorem lag_at_fib : Filter.Tendsto
    (fun t : ℕ => D (fib (t + 4)) - 2 * logb goldenRatio (fib (t + 4))) Filter.atTop
    (nhds (2 * logb goldenRatio (√5) - 5)) := by
  have h := ((log_fib.comp (Filter.tendsto_add_atTop_nat 4)).const_mul (-2)).sub_const 5
  rw [show -2 * -logb goldenRatio (√5) - 5 = 2 * logb goldenRatio (√5) - 5 by ring] at h
  refine (Filter.tendsto_congr ?_).mp h
  intro t
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  rw [D_closed t _ le_rfl (Nat.fib_lt_fib_succ (by omega)), ite_eq_right (by omega)]
  simp only [Function.comp]; push_cast; ring

/-- A visszhang mentén: D(2F(m−1)) − 2·log_φ 2F(m−1) → 2·log_φ √5 − 2·log_φ 2 − 2 ≈ −1,536. -/
theorem lag_at_double : Filter.Tendsto
    (fun t : ℕ => D (2 * fib (t + 3)) - 2 * logb goldenRatio ((2 * fib (t + 3) : ℕ) : ℝ))
    Filter.atTop (nhds (2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2)) := by
  have h := ((log_fib.comp (Filter.tendsto_add_atTop_nat 3)).const_mul (-2)).sub_const
    (2 * logb goldenRatio 2 + 2)
  rw [show -2 * -logb goldenRatio (√5) - (2 * logb goldenRatio 2 + 2) =
    2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2 by ring] at h
  refine (Filter.tendsto_congr ?_).mp h
  intro t
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  have p2 : 0 < fib (t + 2) := Nat.fib_pos.mpr (by omega)
  have p3 : (fib (t + 3) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  rw [D_closed t _ (by omega) (by omega), ite_eq_left le_rfl]
  push_cast
  rw [Real.logb_mul two_ne_zero p3]
  simp only [Function.comp]; push_cast; ring

/-- A két határérték különbsége log_φ(φ³/4), és ez nem nulla. -/
theorem two_limits_gap :
    (2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2) - (2 * logb goldenRatio (√5) - 5)
      = logb goldenRatio (goldenRatio ^ 3 / 4) ∧
    0 < logb goldenRatio (goldenRatio ^ 3 / 4) := by
  have hg : (0 : ℝ) < goldenRatio := goldenRatio_pos
  constructor
  · rw [Real.logb_div (pow_ne_zero _ hg.ne') (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one one_lt_goldenRatio, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
    push_cast; ring
  · apply Real.logb_pos one_lt_goldenRatio
    have h3 : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by
      linear_combination (goldenRatio + 1) * goldenRatio_sq
    have h32 : (3 / 2 : ℝ) < goldenRatio := by
      by_contra hc
      push Not at hc
      nlinarith [goldenRatio_sq, one_lt_goldenRatio]
    rw [lt_div_iff₀ (by norm_num), h3]; linarith

/-- **D(v) − 2·log_φ v korlátos, de nem konvergál.** -/
theorem lag_no_limit : ¬ ∃ c : ℝ, Filter.Tendsto
    (fun v : ℕ => D v - 2 * logb goldenRatio v) Filter.atTop (nhds c) := by
  rintro ⟨c, hc⟩
  have s1 : Filter.Tendsto (fun t : ℕ => fib (t + 4)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => by
      have := Nat.le_fib_add_one (t + 4); show t ≤ _; omega)
      Filter.tendsto_id
  have s2 : Filter.Tendsto (fun t : ℕ => 2 * fib (t + 3)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => by
      have := Nat.le_fib_add_one (t + 3); show t ≤ _; omega)
      Filter.tendsto_id
  have u1 := tendsto_nhds_unique (hc.comp s1) lag_at_fib
  have u2 := tendsto_nhds_unique (hc.comp s2) lag_at_double
  have g := two_limits_gap
  linarith [g.1, g.2]

end Idotengely

#print axioms Idotengely.Hc_closed
#print axioms Idotengely.lag_log_bounds
#print axioms Idotengely.lag_div_log
#print axioms Idotengely.lag_atTop
#print axioms Idotengely.H_div
#print axioms Idotengely.lag_at_fib
#print axioms Idotengely.lag_at_double
#print axioms Idotengely.lag_no_limit
