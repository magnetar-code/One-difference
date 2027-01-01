/-
  IdotengelyKozvetlen.lean
  Az idő-tengely közvetlen képlete: két logaritmikus padló, fordulatkeresés nélkül.

  U(n+2) = a·U(n+1) + U(n), β = (a+√(a²+4))/2, Δ = √(a²+4).
  N(x) = ⌊log_β(Δ(x+½))⌋ = ⌊log_β(Δx+1)⌋  az U(n) ≤ x, n ≥ 1 indexek száma.
  D(v) = N(v) + N(⌊v/2⌋) − c(v),   H(v) = v − D(v),
  c(v) = [v≥1] + 2[v≥2], ha a = 1;  [v≥2], ha a = 2;  0, ha a ≥ 3.

  A képlet Dottié (OpenAI), 2026-12-26-i forrásaudit, 2. pont. Az egyetlen sorozat számlálásának
  előzménye: Andrica, Bagdasar, Ţurcaş (2021), An. Şt. Univ. Ovidius Constanţa 29(1), 3. tétel.
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”. Formalizálás: Opus (Anthropic).
-/
import Spek.IdotengelyFeny

namespace IdoCsalad

open Real

/-- A fél-egységes alak. -/
noncomputable def N (a x : ℕ) : ℕ := ⌊logb (bet a) (Δ a * (x + 1 / 2))⌋₊
/-- A 2021-es cikk +1-es alakja. -/
noncomputable def N' (a x : ℕ) : ℕ := ⌊logb (bet a) (Δ a * x + 1)⌋₊

/-- A mag: minden t-re, amely Δx+1 és Δx+Δ−1 közé esik, ugyanaz a padló jön ki. -/
lemma le_floor_iff_U {a : ℕ} (ha : 1 ≤ a) (n x : ℕ) {t : ℝ} (h1 : Δ a * x + 1 ≤ t)
    (h2 : t < Δ a * x + Δ a - 1) : n ≤ ⌊logb (bet a) t⌋₊ ↔ U a n ≤ x := by
  have hb := bet_gt_one ha
  have d := Δ_pos a
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have t1 : 1 ≤ t := by have := mul_nonneg d.le x0; linarith
  have b := binet a n
  have c : |(-(bet a)⁻¹) ^ n| ≤ 1 := by
    rw [abs_pow, abs_neg, abs_of_pos (inv_pos.mpr (bet_pos a))]
    exact pow_le_one₀ (inv_pos.mpr (bet_pos a)).le (inv_le_one_of_one_le₀ hb.le)
  rw [abs_le] at c
  rw [Nat.le_floor_iff (Real.logb_nonneg hb t1), Real.le_logb_iff_rpow_le hb (by linarith),
    Real.rpow_natCast]
  constructor
  · intro h
    by_contra hc
    have hc' : (x : ℝ) + 1 ≤ U a n := by exact_mod_cast not_le.mp hc
    have := mul_le_mul_of_nonneg_right hc' d.le
    linarith [c.1, c.2]
  · intro h
    have h' : (U a n : ℝ) ≤ x := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' d.le
    linarith [c.1, c.2]

/-- **Egy sorozat számlálása:** U(n) ≤ x pontosan akkor, ha n ≤ N(x). -/
theorem le_N_iff {a : ℕ} (ha : 1 ≤ a) (n x : ℕ) : n ≤ N a x ↔ U a n ≤ x := by
  have d := two_lt_Δ ha
  exact le_floor_iff_U ha n x (by linarith) (by linarith)

theorem le_N'_iff {a : ℕ} (ha : 1 ≤ a) (n x : ℕ) : n ≤ N' a x ↔ U a n ≤ x := by
  have d := two_lt_Δ ha
  exact le_floor_iff_U ha n x le_rfl (by linarith)

/-- A két alak azonos. -/
theorem N_eq_N' {a : ℕ} (ha : 1 ≤ a) (x : ℕ) : N a x = N' a x :=
  le_antisymm ((le_N'_iff ha _ x).mpr ((le_N_iff ha _ x).mp le_rfl))
    ((le_N_iff ha _ x).mpr ((le_N'_iff ha _ x).mp le_rfl))

/-- N(x) valóban a darabszám (indexszel számolva, ismétlődéssel együtt). -/
theorem N_card {a : ℕ} (ha : 1 ≤ a) (x K : ℕ) (hK : N a x ≤ K) :
    ((Finset.Icc 1 K).filter fun n => U a n ≤ x).card = N a x := by
  have : (Finset.Icc 1 K).filter (fun n => U a n ≤ x) = Finset.Icc 1 (N a x) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, ← le_N_iff ha]
    omega
  rw [this]; simp

lemma N_spec {a : ℕ} (ha : 1 ≤ a) (x : ℕ) : U a (N a x) ≤ x ∧ x < U a (N a x + 1) := by
  refine ⟨(le_N_iff ha _ x).mp le_rfl, ?_⟩
  by_contra hc
  have := (le_N_iff ha (N a x + 1) x).mpr (not_lt.mp hc)
  omega

/-- Az átfedés-javítás. -/
def corr (a v : ℕ) : ℕ :=
  if a = 1 then (if 1 ≤ v then 1 else 0) + 2 * (if 2 ≤ v then 1 else 0)
  else if a = 2 then (if 2 ≤ v then 1 else 0) else 0

lemma corr_one {v : ℕ} (hv : 2 ≤ v) : corr 1 v = 3 := by
  unfold corr
  rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left hv]

lemma direct_ge2 {a : ℕ} (ha : 2 ≤ a) (v : ℕ) : Dn a v + corr a v = N a v + N a (v / 2) := by
  have h1 : 1 ≤ a := by omega
  obtain ⟨s1, s2⟩ := N_spec h1 v
  obtain ⟨s3, s4⟩ := N_spec h1 (v / 2)
  have h := Dn_count ha s1 s2 (k := N a (v / 2)) (by omega) (by omega)
  rw [← h]
  congr 1
  unfold corr
  rw [ite_eq_right (by omega : ¬ a = 1)]
  rcases eq_or_ne a 2 with rfl | h2
  · have e1 := le_N_iff h1 2 v
    have e2 := le_N_iff h1 1 (v / 2)
    have u2 : U 2 2 = 2 := rfl
    have u1 : U 2 1 = 1 := rfl
    rw [u2] at e1; rw [u1] at e2
    have e3 : (2 = 2 ∧ 2 ≤ N 2 v ∧ 1 ≤ N 2 (v / 2)) ↔ 2 ≤ v := by
      rw [e1, e2]; omega
    rw [ite_eq_left rfl]; exact (if_congr e3 rfl rfl).symm
  · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.1)]

lemma N_unique {a : ℕ} (ha : 1 ≤ a) {m x : ℕ} (h1 : U a m ≤ x) (h2 : ¬ U a (m + 1) ≤ x) :
    N a x = m := by
  have e1 := (le_N_iff ha m x).mpr h1
  have e2 := mt (le_N_iff ha (m + 1) x).mp h2
  omega

lemma direct_one (v : ℕ) : Dn 1 v + corr 1 v = N 1 v + N 1 (v / 2) := by
  have u := U_one
  rcases Nat.lt_or_ge v 3 with hv | hv
  · have n0 : N 1 0 = 0 := N_unique le_rfl (by decide) (by decide)
    have n1 : N 1 1 = 2 := N_unique le_rfl (by decide) (by decide)
    have n2 : N 1 2 = 3 := N_unique le_rfl (by decide) (by decide)
    have hD : Dn 1 v = v := by
      classical
      unfold Dn
      rw [Finset.filter_true_of_mem]
      · simp
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have : n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl
        · exact Or.inl ⟨1, le_rfl, rfl⟩
        · exact Or.inl ⟨3, by norm_num, rfl⟩
    rw [hD]
    interval_cases v
    · simp [corr, n0]
    · simp [corr, n0, n1]
    · simp [corr, n1, n2]
  · obtain ⟨t, h1, h2⟩ := Idotengely.exists_turn v hv
    have hc := Idotengely.Hc_closed t v h1 h2
    have hs := Hn_add_Dn 1 v
    rw [Hn_one] at hs
    have m1 : N 1 v = t + 4 := N_unique le_rfl (by rw [u]; exact h1) (by rw [u]; exact not_le.mpr h2)
    have f1 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
    have f2 : Nat.fib (t + 5) = Nat.fib (t + 3) + Nat.fib (t + 4) := Nat.fib_add_two
    have f3 : Nat.fib (t + 2) ≤ Nat.fib (t + 3) := Nat.fib_mono (by omega)
    have cr : corr 1 v = 3 := corr_one (by omega)
    rw [cr, m1]
    by_cases h : 2 * Nat.fib (t + 3) ≤ v
    · have m2 : N 1 (v / 2) = t + 3 :=
        N_unique le_rfl (by rw [u]; omega) (by rw [u]; show ¬ Nat.fib (t + 4) ≤ _; omega)
      rw [ite_eq_left h] at hc
      rw [m2]; omega
    · have m2 : N 1 (v / 2) = t + 2 :=
        N_unique le_rfl (by rw [u]; omega) (by rw [u]; show ¬ Nat.fib (t + 3) ≤ _; omega)
      rw [ite_eq_right h] at hc
      rw [m2]; omega

/-- **Dotti közvetlen képlete.** Minden a ≥ 1-re és minden v ≥ 0-ra
D(v) = N(v) + N(⌊v/2⌋) − c(v). -/
theorem direct {a : ℕ} (ha : 1 ≤ a) (v : ℕ) : Dn a v + corr a v = N a v + N a (v / 2) := by
  rcases Nat.lt_or_ge a 2 with h | h
  · obtain rfl : a = 1 := by omega
    exact direct_one v
  · exact direct_ge2 h v

/-- **Az idő-tengely közvetlenül:** H(v) = v + c(v) − N(v) − N(⌊v/2⌋). -/
theorem H_direct {a : ℕ} (ha : 1 ≤ a) (v : ℕ) :
    (Hn a v : ℤ) = v + corr a v - N a v - N a (v / 2) := by
  have h1 := direct ha v
  have h2 := Hn_add_Dn a v
  omega

/-- A Molnár-diagram esete, v ≥ 2: H(v) = v + 3 − ⌊log_φ(√5(v+½))⌋ − ⌊log_φ(√5(⌊v/2⌋+½))⌋. -/
theorem H_diagram {v : ℕ} (hv : 2 ≤ v) :
    (Idotengely.Hc v : ℤ) = v + 3 - ⌊logb goldenRatio (√5 * (v + 1 / 2))⌋₊
      - ⌊logb goldenRatio (√5 * ((v / 2 : ℕ) + 1 / 2))⌋₊ := by
  have h := H_direct (le_refl 1) v
  have cr : corr 1 v = 3 := corr_one (by omega)
  have d : Δ 1 = √5 := by unfold Δ; norm_num
  rw [Hn_one, cr] at h
  unfold N at h
  rw [bet_one, d] at h
  exact h

end IdoCsalad

#print axioms IdoCsalad.le_N_iff
#print axioms IdoCsalad.N_eq_N'
#print axioms IdoCsalad.N_card
#print axioms IdoCsalad.direct
#print axioms IdoCsalad.H_direct
#print axioms IdoCsalad.H_diagram
