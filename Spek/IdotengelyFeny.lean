/-
  IdotengelyFeny.lean
  A fényvisszhang-óra: a kimaradó számok (az idő-tengely) valódi fényjelekkel.

  Fizikai bemenet: a speciális relativitás (Doppler/Bondi-tényező). Két egyenletesen távolodó
  megfigyelő órája a találkozáskor 0. Ha az egyik a saját órája szerint T-kor fényjelet küld,
  a másik órája az érkezéskor k·T-t mutat, és ez oda-vissza ugyanaz a k.
  A pattogó jel óraállásai tehát T, kT, k²T, …

  1. A visszhang-szabály: visszatérés = indulás + a·visszaverődés ⇔ k = β(a).
  2. Ehhez a sebesség c·a/√(a²+4), a saját sebesség (celeritás) c·a/2.
  3. Egész ütésekre kerekítve az 1/Δ-kor és a 2/Δ-kor indított jel érkezései pontosan a pillérek;
     a kimaradó számok pontosan azok az óraütések, amelyekre nem érkezik fény.
  4. A lemaradás üteméből (C) a relatív sebesség: tanh(2/C).
  5. Nyitott, porral töltött Friedmann-világ: R − T = (C/2)(η − 1 + e^(−η)), tehát logaritmikus lemaradás.

  Molnár Gábor: „Egy különbség, két irány, egy invariáns”; az idő mint kimaradó szám Gábor gondolata.
  Opus (Anthropic) és Dotti (OpenAI) 2026-12-26-i beszélgetése nyomán. Formalizálás: Opus.
-/
import Spek.IdotengelyVegpont

namespace IdoCsalad

open Real Filter Topology Set

/-- **1. A visszhang-szabály.** A k² = 1 + a·k feltétel (indulás 1, visszaverődés k, visszatérés k²)
pontosan a k = β(a) tényezőt jelöli ki. -/
theorem echo_rule (a : ℕ) {k : ℝ} (hk : 0 < k) : k ^ 2 = 1 + a * k ↔ k = bet a := by
  constructor
  · intro h
    have hs := bet_sq a
    have hb := bet_pos a
    have e : (k - bet a) * (k * bet a + 1) = 0 := by linear_combination bet a * h - k * hs
    rcases mul_eq_zero.mp e with h1 | h1
    · linarith
    · have := mul_pos hk hb; linarith
  · rintro rfl
    rw [bet_sq]; ring

/-- A visszhang késése a visszaverődés óraállásának a-szorosa. -/
theorem echo_delay (a : ℕ) (T : ℝ) :
    bet a ^ 2 * T - T = a * (bet a * T) := by rw [bet_sq]; ring

/-- **2a. A relatív sebesség** c egységben: tanh(ln β) = a/√(a²+4). -/
theorem speed (a : ℕ) : Real.tanh (Real.log (bet a)) = a / Δ a := by
  have p := bet_pos a
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_log p, Real.cosh_log p, ← a_of_bet, ← Δ_eq]
  have := Δ_pos a
  field_simp

/-- **2b. A saját sebesség** (γβ) pontosan a/2. -/
theorem celerity (a : ℕ) : Real.sinh (Real.log (bet a)) = a / 2 := by
  rw [Real.sinh_log (bet_pos a), ← a_of_bet]

/-- 2c. A Doppler-képlet visszafelé: ezzel a sebességgel (1+s)/(1−s) = β². -/
theorem doppler (a : ℕ) : (1 + a / Δ a) / (1 - a / Δ a) = bet a ^ 2 := by
  have d := Δ_pos a
  have p := bet_pos a
  have i := inv_pos.mpr p
  have h1 := a_of_bet a
  have h2 := Δ_eq a
  have h3 : Δ a - a = 2 * (bet a)⁻¹ := by linarith
  have h4 : Δ a + a = 2 * bet a := by linarith
  have e : (1 + a / Δ a) / (1 - a / Δ a) = (Δ a + a) / (Δ a - a) := by
    have : Δ a - a ≠ 0 := by rw [h3]; positivity
    have h5 : 1 - a / Δ a ≠ 0 := by
      intro h; apply this; field_simp at h; linarith
    rw [div_eq_div_iff h5 this]; field_simp
  rw [e, h3, h4]; field_simp

/-- A legegyszerűbb eset: Fibonacci, a sebesség c/√5. -/
theorem speed_one : Real.tanh (Real.log goldenRatio) = 1 / √5 := by
  have h := speed 1
  rw [bet_one] at h
  rw [h]; unfold Δ; norm_num

/-! ### 3. Az óraütések -/

lemma two_lt_Δ {a : ℕ} (ha : 1 ≤ a) : 2 < Δ a := by
  have h := Δ_sq a; have p := Δ_pos a
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

/-- Az n-edik érkezés óraállása és U(n) eltérése. -/
lemma tick_err (a n : ℕ) : |bet a ^ n / Δ a - U a n| = (bet a ^ n)⁻¹ / Δ a := by
  have d := Δ_pos a
  have p := bet_pos a
  have h : bet a ^ n / Δ a - U a n = (-(bet a)⁻¹) ^ n / Δ a := by
    have := binet a n
    rw [eq_div_iff d.ne', sub_mul, div_mul_cancel₀ _ d.ne', this]; ring
  rw [h, abs_div, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr p), abs_of_pos d, inv_pow]

lemma round_of_close {x : ℝ} {m : ℕ} (h : |x - m| < 1 / 2) : round x = (m : ℤ) := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  push_cast; constructor <;> linarith [h.1, h.2]

/-- Az első jel érkezései pontosan U(n)-re kerekednek. -/
theorem first_signal {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : round (bet a ^ n / Δ a) = (U a n : ℤ) := by
  apply round_of_close
  rw [tick_err]
  have h1 : 1 ≤ bet a ^ n := one_le_pow₀ (bet_gt_one ha).le
  have d := two_lt_Δ ha
  rw [div_lt_iff₀ (by linarith)]
  have := inv_le_one_of_one_le₀ h1
  linarith

/-- A második (kétszer később indított) jel érkezései 2U(n)-re kerekednek, ha Δ·βⁿ > 4. -/
theorem second_signal {a n : ℕ} (h : 4 < Δ a * bet a ^ n) :
    round (2 * (bet a ^ n / Δ a)) = ((2 * U a n : ℕ) : ℤ) := by
  apply round_of_close
  have d := Δ_pos a
  have p : 0 < bet a ^ n := pow_pos (bet_pos a) n
  have e : 2 * (bet a ^ n / Δ a) - ((2 * U a n : ℕ) : ℝ) = 2 * (bet a ^ n / Δ a - U a n) := by
    push_cast; ring
  rw [e, abs_mul, tick_err, abs_two, ← one_div, div_div, ← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- A v óraütésre fény érkezik: valamelyik jel egyik érkezése v-re kerekedik. -/
def Feny (a v : ℕ) : Prop :=
  (∃ n, 1 ≤ n ∧ round (bet a ^ n / Δ a) = (v : ℤ)) ∨
  (∃ n, 1 ≤ n ∧ round (2 * (bet a ^ n / Δ a)) = (v : ℤ))

lemma big_ge2 {a : ℕ} (ha : 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) : 4 < Δ a * bet a ^ n := by
  have b := two_lt_bet ha
  have d := two_lt_Δ (by omega : 1 ≤ a)
  have : bet a ≤ bet a ^ n := le_self_pow₀ (by linarith) (by omega)
  nlinarith

lemma big_one {n : ℕ} (hn : 2 ≤ n) : 4 < Δ 1 * bet 1 ^ n := by
  have d := two_lt_Δ (le_refl 1)
  have hb : 1 < bet 1 := bet_gt_one le_rfl
  have h2 : bet 1 ^ 2 ≤ bet 1 ^ n := pow_le_pow_right₀ hb.le hn
  have hs := bet_sq 1
  push_cast at hs
  nlinarith

/-- **3. Fény pontosan a pilléreken érkezik.** -/
theorem light_iff {a : ℕ} (ha : 1 ≤ a) (v : ℕ) : Feny a v ↔ Piller a v := by
  have first : ∀ n, round (bet a ^ n / Δ a) = (v : ℤ) ↔ U a n = v := fun n => by
    rw [first_signal ha]; exact_mod_cast Iff.rfl
  have second : ∀ n, 4 < Δ a * bet a ^ n →
      (round (2 * (bet a ^ n / Δ a)) = (v : ℤ) ↔ 2 * U a n = v) := fun n h => by
    rw [second_signal h]; exact_mod_cast Iff.rfl
  unfold Feny Piller
  rcases Nat.lt_or_ge a 2 with h2 | h2
  · obtain rfl : a = 1 := by omega
    -- az n = 1 tag a második jelnél 1-re kerekedik, ami szintén pillér
    have r1 : round (2 * (bet 1 ^ 1 / Δ 1)) = ((1 : ℕ) : ℤ) := by
      apply round_of_close
      have hΔ : Δ 1 = 2 * bet 1 - 1 := by unfold bet; push_cast; ring
      have hb : 1 < bet 1 := bet_gt_one le_rfl
      have hs := bet_sq 1
      push_cast at hs
      have p : 0 < 2 * bet 1 - 1 := by linarith
      have e : 2 * (bet 1 ^ 1 / Δ 1) - ((1 : ℕ) : ℝ) = 1 / (2 * bet 1 - 1) := by
        rw [hΔ]; push_cast; field_simp; ring
      rw [e, abs_of_pos (by positivity), div_lt_div_iff₀ p two_pos]
      nlinarith
    constructor
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · exact Or.inl ⟨n, hn, (first n).mp h⟩
      · rcases Nat.lt_or_ge n 2 with k | k
        · obtain rfl : n = 1 := by omega
          rw [r1] at h
          exact Or.inl ⟨1, le_rfl, by have : 1 = v := by exact_mod_cast h
                                      simpa [U] using this⟩
        · exact Or.inr ⟨n, hn, (second n (big_one k)).mp h⟩
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · exact Or.inl ⟨n, hn, (first n).mpr h⟩
      · rcases Nat.lt_or_ge n 2 with k | k
        · obtain rfl : n = 1 := by omega
          exact Or.inr ⟨2, by norm_num, (second 2 (big_one le_rfl)).mpr (by simpa [U] using h)⟩
        · exact Or.inr ⟨n, hn, (second n (big_one k)).mpr h⟩
  · constructor
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · exact Or.inl ⟨n, hn, (first n).mp h⟩
      · exact Or.inr ⟨n, hn, (second n (big_ge2 h2 hn)).mp h⟩
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · exact Or.inl ⟨n, hn, (first n).mpr h⟩
      · exact Or.inr ⟨n, hn, (second n (big_ge2 h2 hn)).mpr h⟩

open Classical in
/-- **Az idő-tengely:** H(v) az első v óraütés közül azok száma, amelyekre nem érkezik fény. -/
theorem time_is_dark_ticks {a : ℕ} (ha : 1 ≤ a) (v : ℕ) :
    Hn a v = ((Finset.Icc 1 v).filter fun n => ¬ Feny a n).card := by
  unfold Hn
  congr 1
  ext n
  simp only [Finset.mem_filter, light_iff ha]

/-- **A lemaradás a fény útjait számolja.** A Fibonacci-esetben az m = t+4-edik érkezésnél
D = 2·(ln φᵐ)/(ln φ) − 5: a felgyűlt Doppler-tényező logaritmusának (rapiditás) lineáris képe. -/
theorem lag_is_rapidity (t : ℕ) :
    Idotengely.D (Nat.fib (t + 4)) =
      2 * (Real.log (goldenRatio ^ (t + 4)) / Real.log goldenRatio) - 5 := by
  have h := Idotengely.Kc_fib t
  have g := (Idotengely.log_gold_pos).ne'
  have hh := Idotengely.D_closed t (Nat.fib (t + 4)) le_rfl
    (Nat.fib_lt_fib_succ (by omega))
  rw [Real.log_pow, mul_div_assoc, div_self g, mul_one]
  have hlt : ¬ 2 * Nat.fib (t + 3) ≤ Nat.fib (t + 4) := by
    have e1 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
    have e2 : Nat.fib (t + 2) < Nat.fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
    omega
  simp only [hlt] at hh
  rw [hh]; push_cast; simp

/-- **4. A lemaradás üteméből a sebesség.** Ha D/ln v → C, akkor a két megfigyelő relatív
sebessége tanh(2/C) = a/√(a²+4) (c egységben). -/
theorem speed_from_lag {a : ℕ} (ha : 1 ≤ a) {C : ℝ}
    (hC : Tendsto (fun v : ℕ => (Dn a v : ℝ) / Real.log v) atTop (𝓝 C)) :
    Real.tanh (2 / C) = a / Δ a := by
  have h := (recover ha hC).1
  rw [← speed, h, Real.log_exp]

/-! ### 5. A tágulás: a két óra és a logaritmikus lemaradás

Nyitott (k = −1), porral (nyomás nélküli anyaggal) töltött Friedmann-világ, c = 1, paraméteresen:
R(η) = (C/2)(cosh η − 1), T(η) = (C/2)(sinh η − η); η a konformális idő (a fény útja). -/

/-- A sugár. -/
noncomputable def Rp (C η : ℝ) : ℝ := C / 2 * (Real.cosh η - 1)
/-- A kozmikus idő. -/
noncomputable def Tp (C η : ℝ) : ℝ := C / 2 * (Real.sinh η - η)

/-- dT/dη = R, dR/dη = (C/2)·sinh η. -/
theorem dust_deriv (C η : ℝ) :
    HasDerivAt (Tp C) (Rp C η) η ∧ HasDerivAt (Rp C) (C / 2 * Real.sinh η) η := by
  constructor
  · exact ((Real.hasDerivAt_sinh η).sub (hasDerivAt_id η)).const_mul (C / 2)
  · exact ((Real.hasDerivAt_cosh η).sub_const 1).const_mul (C / 2)

/-- A Friedmann-egyenlet: (dR/dη)² = R² + C·R, vagyis (dR/dT)² = 1 + C/R. -/
theorem dust_friedmann (C η : ℝ) :
    (C / 2 * Real.sinh η) ^ 2 = Rp C η ^ 2 + C * Rp C η := by
  unfold Rp; linear_combination (-(C / 2) ^ 2) * Real.cosh_sq η

/-- **A sugár és az idő különbsége** pontosan (C/2)(η − 1 + e^(−η)): a fény-időt számolja. -/
theorem dust_lag (C η : ℝ) : Rp C η - Tp C η = C / 2 * (η - 1 + Real.exp (-η)) := by
  unfold Rp Tp; rw [← Real.cosh_sub_sinh]; ring

/-- Pontos alak: a különbség (C/2)·ln R plusz egy eltűnő tag és egy állandó. -/
theorem dust_lag_log {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    Rp C η - Tp C η - C / 2 * Real.log (Rp C η) =
      C / 2 * (Real.exp (-η) - 1 - Real.log (C / 4) - 2 * Real.log (1 - Real.exp (-η))) := by
  have h1 : Real.exp (-η) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have q : 0 < 1 - Real.exp (-η) := by linarith
  have e : Rp C η = C / 4 * (Real.exp η * (1 - Real.exp (-η)) ^ 2) := by
    have h : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    unfold Rp; rw [Real.cosh_eq]
    linear_combination (C / 4 * (2 - Real.exp (-η))) * h
  rw [dust_lag, e, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  push_cast; ring

/-- **A por logaritmikus lemaradást ad**, C/2 együtthatóval. -/
theorem dust_lag_tendsto {C : ℝ} (hC : 0 < C) :
    Tendsto (fun η => Rp C η - Tp C η - C / 2 * Real.log (Rp C η)) atTop
      (𝓝 (C / 2 * (-1 - Real.log (C / 4)))) := by
  have h0 : Tendsto (fun η : ℝ => Real.exp (-η)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun η : ℝ => Real.log (1 - Real.exp (-η))) atTop (𝓝 (Real.log (1 - 0))) :=
    (h0.const_sub 1).log (by norm_num)
  have h2 := (((h0.sub_const 1).sub_const (Real.log (C / 4))).sub (h1.const_mul 2)).const_mul (C / 2)
  have e : C / 2 * (0 - 1 - Real.log (C / 4) - 2 * Real.log (1 - 0)) =
      C / 2 * (-1 - Real.log (C / 4)) := by simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη using (dust_lag_log hC hη).symm

/-- Az együttható egyezése: C/2 = 2/ln β pontosan akkor, ha C = 4/ln β. -/
theorem dust_const {a : ℕ} (ha : 1 ≤ a) (C : ℝ) :
    C / 2 = 2 / Real.log (bet a) ↔ C = 4 / Real.log (bet a) := by
  have hl := (Real.log_pos (bet_gt_one ha)).ne'
  constructor
  · intro h; have : C = 2 * (C / 2) := by ring
    rw [this, h]; ring
  · rintro rfl; ring

end IdoCsalad

#print axioms IdoCsalad.echo_rule
#print axioms IdoCsalad.speed
#print axioms IdoCsalad.speed_one
#print axioms IdoCsalad.celerity
#print axioms IdoCsalad.doppler
#print axioms IdoCsalad.light_iff
#print axioms IdoCsalad.time_is_dark_ticks
#print axioms IdoCsalad.lag_is_rapidity
#print axioms IdoCsalad.speed_from_lag
#print axioms IdoCsalad.first_signal
#print axioms IdoCsalad.second_signal
#print axioms IdoCsalad.dust_deriv
#print axioms IdoCsalad.dust_friedmann
#print axioms IdoCsalad.dust_lag
#print axioms IdoCsalad.dust_lag_log
#print axioms IdoCsalad.dust_lag_tendsto
#print axioms IdoCsalad.dust_const
