/-
  KozosVisszafejtes.lean
  Egy szám, négy út vissza hozzá.

  Szabály: x(n+2) = a·x(n+1) + x(n), a ≥ 1 egész. Ugyanaz az a visszaolvasható
    1. a sorozat két végpontjából (p(n) és p(n+2));
    2. a szintek ingadozásából: V, az egyenletes szintkeverék határszórásnégyzete;
    3. a kimaradó számokból: C, az idő-tengely lemaradásának üteme (a pillérek U és 2U);
    4. a növekedéshez rendelt mozgásból: γ = cosh(ln λ).

  Két közvetlen híd, amelyben a már nem is szerepel:
    * `ido_ingadozas`: 4·V·sinh²(1/C) = 1 — az idő-tengely üteme és az ingadozás egymást adja meg;
    * `javito_tag`: a végpontok ±1-es javító tagja maga a téridő-intervallum, t² - x².

  Bemenet, nem tétel: a pillérek kijelölése, az egyenletes keverék, és hogy az η = ln λ rapiditás fizikai mozgás volna.

  Az összekapcsolás és a szórásképlet: Sol-6 (ChatGPT, OpenAI), 2026-12-29, két jegyzet. A véges végpontos visszafejtés:
  Dotti. A két híd és a gépi bizonyítás: Opus (Claude, Anthropic). Az egy különbség, a kimaradó számok mint idő:
  Molnár Gábor.
-/
import Spek.Spektrum
import Spek.IdotengelyCsalad

namespace Visszafejtes

open Spektrum IdoCsalad Filter Topology Real

/-! ### 0. A két jelölés ugyanaz -/

lemma lam_bet (a : ℕ) : lam a = bet a := rfl

lemma p_U (a : ℕ) : ∀ n, p a n = U a (n + 1) ∧ p a (n + 1) = U a (n + 2)
  | 0 => ⟨by rw [p_zero]; rfl, by rw [p_one]; simp [U]⟩
  | n + 1 => ⟨(p_U a n).2, by rw [p_rec, U_rec, (p_U a n).1, (p_U a n).2]⟩

/-! ### 1. A két végpont -/

lemma cassini (a : ℕ) : ∀ n, (p a (n + 2) : ℝ) * p a n - (p a (n + 1) : ℝ) ^ 2 = (-1) ^ n
  | 0 => by rw [p_rec, p_zero, p_one]; push_cast; ring
  | n + 1 => by
      have h := cassini a n
      have e : (p a (n + 1 + 2) : ℝ) = a * p a (n + 2) + p a (n + 1) := by exact_mod_cast p_rec a (n + 1)
      have e' : (p a (n + 2) : ℝ) = a * p a (n + 1) + p a n := by exact_mod_cast p_rec a n
      change (p a (n + 1 + 2) : ℝ) * p a (n + 1) - (p a (n + 2) : ℝ) ^ 2 = _
      rw [e, pow_succ (-1 : ℝ) n, ← h]
      linear_combination (-(p a (n + 2) : ℝ)) * e'

/-- **Végpontok:** (u - v)²/(uv - ε) = a², minden szinten pontosan. -/
theorem vegpont {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ((p a (n + 2) : ℝ) - p a n) ^ 2 / (p a (n + 2) * p a n - (-1) ^ n) = (a : ℝ) ^ 2 := by
  have h := cassini a n
  have e' : (p a (n + 2) : ℝ) = a * p a (n + 1) + p a n := by exact_mod_cast p_rec a n
  have hp : (p a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
  have e : (p a (n + 2) : ℝ) * p a n - (-1) ^ n = (p a (n + 1) : ℝ) ^ 2 := by linear_combination h
  rw [e, div_eq_iff (pow_ne_zero 2 hp), show (p a (n + 2) : ℝ) - p a n = a * p a (n + 1) by linear_combination e']
  ring

/-! ### 2. Az ingadozás -/

/-- Az egyenletes szintkeverék szórásnégyzete (N/a-ra). -/
noncomputable def szoras (a n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), (m : ℝ) ^ 2 * Pr a n m - atlag a n ^ 2

/-- A határérték képlete. -/
noncomputable def VV (a : ℕ) : ℝ := lam a / (lam a - 1) ^ 2

/-- A szintek összege az n-edik alatt. -/
def S1 (a n : ℕ) : ℕ := ∑ i ∈ Finset.range n, p a i

lemma S2_eq {a : ℕ} (ha : 0 < a) (n : ℕ) :
    a * ∑ m ∈ Finset.range (n + 2), m ^ 2 * d a (n + 1 - m) + 2 * (n + 1) = 2 * (S1 a (n + 1) + S1 a n) + a * S1 a (n + 1) := by
  have st : ∀ n, ∑ m ∈ Finset.range (n + 2), m ^ 2 * d a (n + 1 - m) =
      ∑ m ∈ Finset.range (n + 1), m ^ 2 * d a (n - m) + 2 * S1 a n + p a n := by
    intro n
    rw [Finset.sum_range_succ', S1, ← md_osszeg ha n, ← d_osszeg' ha n, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    simp only [Nat.add_sub_add_right]
    rw [zero_pow two_ne_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun m _ => by ring
  induction n with
  | zero =>
    rw [st 0]
    simp [S1, p_zero, add_comm]
  | succ n ih =>
    have q := p_osszeg a n
    have s1 : S1 a (n + 2) = S1 a (n + 1) + p a (n + 1) := by unfold S1; rw [Finset.sum_range_succ]
    have s0 : S1 a (n + 1) = S1 a n + p a n := by unfold S1; rw [Finset.sum_range_succ]
    have q' : a * S1 a (n + 1) + 1 = p a (n + 1) + p a n := q
    rw [st (n + 1)]
    change a * (∑ m ∈ Finset.range (n + 2), m ^ 2 * d a (n + 1 - m) + 2 * S1 a (n + 1) + p a (n + 1)) + 2 * (n + 1 + 1) =
      2 * (S1 a (n + 2) + S1 a (n + 1)) + a * S1 a (n + 2)
    rw [s1]
    nlinarith [ih, q', s0]

lemma atlag_S1 {a : ℕ} (ha : 0 < a) (n : ℕ) : atlag a n = (S1 a n : ℝ) / p a n := atlag_eq ha n

/-- A második momentum pontos alakja minden véges szinten. -/
lemma masodik {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 2), (m : ℝ) ^ 2 * Pr a (n + 1) m =
      2 / a * (atlag a (n + 1) + atlag a n * (p a n / p a (n + 1)) - (n + 1) / p a (n + 1)) + atlag a (n + 1) := by
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have h0 : (p a n : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
  have h1 : (p a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
  have e : ∑ m ∈ Finset.range (n + 2), (m : ℝ) ^ 2 * Pr a (n + 1) m =
      (∑ m ∈ Finset.range (n + 2), m ^ 2 * d a (n + 1 - m) : ℕ) / p a (n + 1) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [Pr_eq ha (by omega)]; push_cast; ring
  have q : (a : ℝ) * (∑ m ∈ Finset.range (n + 2), m ^ 2 * d a (n + 1 - m) : ℕ) + 2 * (n + 1) =
      2 * (S1 a (n + 1) + S1 a n) + a * S1 a (n + 1) := by exact_mod_cast S2_eq ha n
  rw [e, atlag_S1 ha, atlag_S1 ha]
  field_simp
  linear_combination q

lemma p_nagy {a : ℕ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n : ℝ) / p a n) atTop (𝓝 0) := by
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  have hc : (1 : ℝ) / (1 + (lam a)⁻¹ ^ 2) ≠ 0 := by positivity
  have l := tendsto_pow_const_div_const_pow_of_one_lt 1 h1
  have L := l.mul ((p_lim ha).inv₀ hc)
  rw [zero_mul] at L
  refine L.congr fun n => ?_
  have hp : (p a n : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
  rw [pow_one]; field_simp

/-- **Az ingadozás határértéke:** V = λ/(λ - 1)². -/
theorem szoras_lim {a : ℕ} (ha : 0 < a) : Tendsto (szoras a) atTop (𝓝 (VV a)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  have h2 : lam a - 1 ≠ 0 := by linarith
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have m1 := (tendsto_add_atTop_iff_nat 1).mpr (atlag_lim ha)
  have m0 := atlag_lim ha
  have r := (tendsto_add_atTop_iff_nat 1).mpr (farok_lim ha 1)
  have z := (tendsto_add_atTop_iff_nat 1).mpr (p_nagy ha)
  have L := ((((m1.add (m0.mul r)).sub z).const_mul (2 / (a : ℝ))).add m1).sub (m1.pow 2)
  have sq := lam_sq a
  have ea : (a : ℝ) = (lam a ^ 2 - 1) / lam a := by field_simp; linarith
  have v : 2 / (a : ℝ) * (1 / (lam a - 1) + 1 / (lam a - 1) * (lam a)⁻¹ ^ 1 - 0) + 1 / (lam a - 1) -
      (1 / (lam a - 1)) ^ 2 = VV a := by
    have h3 : lam a + 1 ≠ 0 := by linarith
    have h4 : lam a ^ 2 - 1 ≠ 0 := by
      rw [show lam a ^ 2 - 1 = (lam a - 1) * (lam a + 1) by ring]; exact mul_ne_zero h2 h3
    rw [ea, VV]; field_simp; ring
  rw [v] at L
  refine L.congr fun n => ?_
  simp only [szoras, Nat.add_sub_cancel]
  rw [show n + 1 + 1 = n + 2 from rfl, masodik ha n]
  push_cast; ring

lemma VV_pos {a : ℕ} (ha : 0 < a) : 0 < VV a := by
  have h1 := one_lt_lam ha
  have : 0 < lam a - 1 := by linarith
  unfold VV; positivity

/-- **Az ingadozásból a szabály:** (4V + 1)/V² = a². -/
theorem ingadozas {a : ℕ} (ha : 0 < a) : (4 * VV a + 1) / VV a ^ 2 = (a : ℝ) ^ 2 := by
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  have h2 : lam a - 1 ≠ 0 := by linarith
  have sq := lam_sq a
  have ea : (a : ℝ) = (lam a ^ 2 - 1) / lam a := by field_simp; linarith
  rw [ea, VV]; field_simp; ring

/-! ### 3. A mozgás -/

/-- A növekedéshez rendelt Lorentz-tényező: γ = cosh(ln λ). -/
noncomputable def gam (a : ℕ) : ℝ := Real.cosh (Real.log (lam a))

lemma lam_pos {a : ℕ} (ha : 0 < a) : 0 < lam a := by linarith [one_lt_lam ha]

lemma a_sinh {a : ℕ} (ha : 0 < a) : (a : ℝ) = 2 * Real.sinh (Real.log (lam a)) := by
  have h0 := (lam_pos ha).ne'
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (lam_pos ha)]
  have := lam_sq a
  field_simp; linarith

/-- **A mozgásból a szabály:** 4(γ² - 1) = a². -/
theorem mozgas {a : ℕ} (ha : 0 < a) : 4 * (gam a ^ 2 - 1) = (a : ℝ) ^ 2 := by
  have h := Real.cosh_sq (Real.log (lam a))
  rw [gam, a_sinh ha, h]; ring

/-- Ingadozás és mozgás: 2(γ - 1)·V = 1. -/
theorem mozgas_ingadozas {a : ℕ} (ha : 0 < a) : 2 * (gam a - 1) * VV a = 1 := by
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  have h2 : lam a - 1 ≠ 0 := by linarith
  rw [gam, Real.cosh_eq, Real.exp_neg, Real.exp_log (lam_pos ha), VV]
  field_simp; ring

/-! ### 4. A kimaradó számok -/

/-- C az idő-tengely lemaradásának üteme: a pillérek száma v-ig, osztva ln v-vel, C-hez tart. -/
def Utem (a : ℕ) (C : ℝ) : Prop := Tendsto (fun v : ℕ => (Dn a v : ℝ) / Real.log v) atTop (𝓝 C)

lemma utem_eq {a : ℕ} (ha : 0 < a) {C : ℝ} (hC : Utem a C) : 2 / C = Real.log (lam a) := by
  have e := tendsto_nhds_unique hC (lag_family ha)
  have hl := Real.log_pos (one_lt_lam ha)
  rw [lam_bet] at hl ⊢
  rw [e]; field_simp

/-- **A kimaradó számokból a szabály:** 4·sinh²(2/C) = a². -/
theorem ido {a : ℕ} (ha : 0 < a) {C : ℝ} (hC : Utem a C) : 4 * Real.sinh (2 / C) ^ 2 = (a : ℝ) ^ 2 := by
  rw [utem_eq ha hC]; linear_combination (-(a : ℝ) - 2 * Real.sinh (Real.log (lam a))) * a_sinh ha

/-- **Első híd: az idő-tengely és az ingadozás.** 4·V·sinh²(1/C) = 1; az a itt már nem szerepel. -/
theorem ido_ingadozas {a : ℕ} (ha : 0 < a) {C V : ℝ} (hC : Utem a C) (hV : Tendsto (szoras a) atTop (𝓝 V)) :
    4 * V * Real.sinh (1 / C) ^ 2 = 1 := by
  have e : V = VV a := tendsto_nhds_unique hV (szoras_lim ha)
  have h := mozgas_ingadozas ha
  have c : gam a = 2 * Real.sinh (1 / C) ^ 2 + 1 := by
    rw [gam, ← utem_eq ha hC, show 2 / C = 2 * (1 / C) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  rw [c, ← e] at h
  linear_combination h

/-! ### 5. A téridő-intervallum a számokból -/

/-- Idő- és térkoordináta a számpárokból (a = 1-re t = L(n)/2, x = √5·F(n)/2). -/
noncomputable def tt (a n : ℕ) : ℝ := U a (n + 1) - a * U a n / 2
noncomputable def xx (a n : ℕ) : ℝ := Δ a * U a n / 2

lemma feny (a : ℕ) : ∀ n, tt a n + xx a n = lam a ^ n ∧ tt a n - xx a n = (-(lam a)⁻¹) ^ n := by
  have p0 := (bet_pos a).ne'
  have hb := bet_sq a
  have hd : Δ a = 2 * bet a - a := by unfold bet; ring
  have hi : (bet a)⁻¹ = bet a - a := by have := a_of_bet a; linarith
  intro n
  have k : ∀ n, (U a (n + 1) : ℝ) = bet a ^ n - (bet a)⁻¹ * U a n ∧ (U a (n + 1) : ℝ) = (-(bet a)⁻¹) ^ n + bet a * U a n := by
    intro n
    induction n with
    | zero => simp [U]
    | succ n ih =>
      have e : (U a (n + 1 + 1) : ℝ) = a * U a (n + 1) + U a n := by exact_mod_cast U_rec a n
      constructor
      · rw [e, pow_succ, eq_add_of_sub_eq ih.1.symm, hi]
        linear_combination (-(U a n : ℝ)) * hb
      · rw [e, pow_succ, eq_sub_of_add_eq ih.2.symm, hi]
        linear_combination (-(U a n : ℝ)) * hb
  obtain ⟨k1, k2⟩ := k n
  rw [lam_bet]
  constructor
  · unfold tt xx; rw [hd]; rw [hi] at k1; linear_combination k1
  · unfold tt xx; rw [hd]; linear_combination k2

/-- **Az intervallum:** t² - x² = (-1)ⁿ. -/
theorem intervallum {a : ℕ} (ha : 0 < a) (n : ℕ) : tt a n ^ 2 - xx a n ^ 2 = (-1) ^ n := by
  obtain ⟨h1, h2⟩ := feny a n
  have h0 := (lam_pos ha).ne'
  rw [show tt a n ^ 2 - xx a n ^ 2 = (tt a n + xx a n) * (tt a n - xx a n) by ring, h1, h2, ← mul_pow,
    mul_neg, mul_inv_cancel₀ h0]

/-- Egy lépés: a rapiditás η = ln λ, és közben az idő és a tér helyet cserél. -/
theorem egy_lepes {a : ℕ} (ha : 0 < a) (n : ℕ) :
    tt a (n + 1) = Real.sinh (Real.log (lam a)) * tt a n + Real.cosh (Real.log (lam a)) * xx a n ∧
      xx a (n + 1) = Real.cosh (Real.log (lam a)) * tt a n + Real.sinh (Real.log (lam a)) * xx a n := by
  obtain ⟨h1, h2⟩ := feny a n
  obtain ⟨k1, k2⟩ := feny a (n + 1)
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log (lam_pos ha)]
  rw [pow_succ, ← h1] at k1
  rw [pow_succ, ← h2] at k2
  constructor
  · linear_combination (k1 + k2) / 2
  · linear_combination (k1 - k2) / 2

/-- Két lépés: tiszta boost, 2η rapiditással. -/
theorem ket_lepes {a : ℕ} (ha : 0 < a) (n : ℕ) :
    tt a (n + 2) = Real.cosh (2 * Real.log (lam a)) * tt a n + Real.sinh (2 * Real.log (lam a)) * xx a n ∧
      xx a (n + 2) = Real.sinh (2 * Real.log (lam a)) * tt a n + Real.cosh (2 * Real.log (lam a)) * xx a n := by
  obtain ⟨h1, h2⟩ := egy_lepes ha n
  obtain ⟨k1, k2⟩ := egy_lepes ha (n + 1)
  rw [Real.cosh_two_mul, Real.sinh_two_mul]
  constructor
  · rw [show n + 2 = n + 1 + 1 from rfl, k1, h1, h2]; ring
  · rw [show n + 2 = n + 1 + 1 from rfl, k2, h1, h2]; ring

/-- **Második híd: a végpontok és a téridő.** A nyers számok ±1-es javító tagja maga az intervallum:
uv - s² = t² - x². -/
theorem javito_tag {a : ℕ} (ha : 0 < a) (n : ℕ) :
    (p a (n + 2) : ℝ) * p a n - (p a (n + 1) : ℝ) ^ 2 = tt a n ^ 2 - xx a n ^ 2 := by
  rw [cassini, intervallum ha]

/-! ### 6. A közös tétel -/

/-- **Főtétel.** Egy szabály, négy út vissza hozzá: a végpontok (a téridő-intervallummal javítva), az ingadozás, a
kimaradó számok üteme és a mozgás mind ugyanazt az a² számot adja. -/
theorem kozos {a : ℕ} (ha : 0 < a) {C V : ℝ} (hC : Utem a C) (hV : Tendsto (szoras a) atTop (𝓝 V)) :
    (∀ n, ((p a (n + 2) : ℝ) - p a n) ^ 2 / (p a (n + 2) * p a n - (tt a n ^ 2 - xx a n ^ 2)) = (a : ℝ) ^ 2) ∧
      (4 * V + 1) / V ^ 2 = (a : ℝ) ^ 2 ∧ 4 * Real.sinh (2 / C) ^ 2 = (a : ℝ) ^ 2 ∧
      4 * (gam a ^ 2 - 1) = (a : ℝ) ^ 2 ∧ 4 * V * Real.sinh (1 / C) ^ 2 = 1 := by
  refine ⟨fun n => ?_, ?_, ido ha hC, mozgas ha, ido_ingadozas ha hC hV⟩
  · rw [intervallum ha]; exact vegpont ha n
  · rw [tendsto_nhds_unique hV (szoras_lim ha)]; exact ingadozas ha

lemma sq_inj {a b : ℕ} (h : (a : ℝ) ^ 2 = (b : ℝ) ^ 2) : a = b := by
  have : a ^ 2 = b ^ 2 := by exact_mod_cast h
  exact Nat.pow_left_injective two_ne_zero this

/-- **Oda és vissza:** két szabály pontosan akkor ugyanaz, ha a négy út közül bármelyik ugyanazt mutatja. -/
theorem oda_vissza {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    [a = b,
      ∃ n, p a n = p b n ∧ p a (n + 2) = p b (n + 2),
      ∃ V, Tendsto (szoras a) atTop (𝓝 V) ∧ Tendsto (szoras b) atTop (𝓝 V),
      ∃ C, Utem a C ∧ Utem b C,
      gam a = gam b].TFAE := by
  tfae_have 1 → 2 := by rintro rfl; exact ⟨0, rfl, rfl⟩
  tfae_have 1 → 3 := by rintro rfl; exact ⟨_, szoras_lim ha, szoras_lim ha⟩
  tfae_have 1 → 4 := by rintro rfl; exact ⟨_, lag_family ha, lag_family ha⟩
  tfae_have 1 → 5 := by rintro rfl; rfl
  tfae_have 2 → 1 := by
    rintro ⟨n, h1, h2⟩
    apply sq_inj; rw [← vegpont ha n, ← vegpont hb n, h1, h2]
  tfae_have 3 → 1 := by
    rintro ⟨V, h1, h2⟩
    apply sq_inj
    rw [← ingadozas ha, ← ingadozas hb, ← tendsto_nhds_unique h1 (szoras_lim ha), ← tendsto_nhds_unique h2 (szoras_lim hb)]
  tfae_have 4 → 1 := by
    rintro ⟨C, h1, h2⟩
    apply sq_inj; rw [← ido ha h1, ← ido hb h2]
  tfae_have 5 → 1 := by
    intro h
    apply sq_inj; rw [← mozgas ha, ← mozgas hb, h]
  tfae_finish

/-- **A Fibonacci-szabály** (a = 1): az ingadozás φ³ = 2 + √5, a mozgás γ = √5/2. -/
theorem fibonacci : VV 1 = Real.goldenRatio ^ 3 ∧ VV 1 = 2 + √5 ∧ gam 1 = √5 / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g1 := Real.one_lt_goldenRatio
  have g2 := Real.goldenRatio_sq
  have e : VV 1 = Real.goldenRatio ^ 3 := by
    rw [VV, lam_fib, div_eq_iff (pow_ne_zero 2 (by linarith))]
    linear_combination (-(Real.goldenRatio ^ 3) + Real.goldenRatio ^ 2 - Real.goldenRatio) * g2
  refine ⟨e, ?_, ?_⟩
  · rw [e]; unfold Real.goldenRatio; linear_combination ((3 + √5) / 8) * h5
  · have h := mozgas one_pos
    have p : 0 < gam 1 := Real.cosh_pos _
    push_cast at h
    have : (gam 1 - √5 / 2) * (gam 1 + √5 / 2) = 0 := by linear_combination h / 4 - h5 / 4
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · have : 0 < √5 := by positivity
      linarith

/-- **A Fibonacci-szabály ingadozik a legjobban** a családban. -/
theorem legnagyobb {a : ℕ} (ha : 1 < a) : VV a < VV 1 := by
  have h1 := mozgas_ingadozas (show 0 < a by omega)
  have h2 := mozgas_ingadozas one_pos
  have g : gam 1 < gam a := by
    have k1 := mozgas (show 0 < a by omega)
    have k2 := mozgas one_pos
    have p1 : 0 < gam 1 := Real.cosh_pos _
    have p2 : 0 < gam a := Real.cosh_pos _
    have : (1 : ℝ) < a := by exact_mod_cast ha
    push_cast at k2
    by_contra h
    push Not at h
    nlinarith
  have v1 := VV_pos one_pos
  have v2 := VV_pos (show 0 < a by omega)
  have p : 0 < gam 1 - 1 := by
    by_contra h
    push Not at h
    nlinarith
  by_contra h
  push Not at h
  nlinarith

end Visszafejtes

#print axioms Visszafejtes.vegpont
#print axioms Visszafejtes.szoras_lim
#print axioms Visszafejtes.ingadozas
#print axioms Visszafejtes.mozgas
#print axioms Visszafejtes.ido
#print axioms Visszafejtes.ido_ingadozas
#print axioms Visszafejtes.intervallum
#print axioms Visszafejtes.egy_lepes
#print axioms Visszafejtes.ket_lepes
#print axioms Visszafejtes.javito_tag
#print axioms Visszafejtes.kozos
#print axioms Visszafejtes.oda_vissza
#print axioms Visszafejtes.fibonacci
#print axioms Visszafejtes.legnagyobb
