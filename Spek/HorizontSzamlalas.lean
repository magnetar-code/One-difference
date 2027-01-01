/-
  HorizontSzamlalas.lean
  A diagram szabálya mint horizont-állapotok számlálása, és a két horizont szótára.

  Bemenet (ismert fizika, definícióként): az SU(2)_k fúziós szabály (Verlinde; a hurok-kvantumgravitáció
  horizont-számlálása: Engle–Noui–Perez), és a Kerr-lyuk két horizontjának entrópiája, S± = 2π(M² ± √(M⁴ − J²)).
  Amit bizonyítunk, az matematika ezekről a képletekről; nem állítás a természetről.

  Kérdés: Molnár Gábor. Levezetés és formalizálás: Opus (Claude, Anthropic).
-/
import Mathlib

namespace Horizont

open Real Filter Topology Finset

/-! ### 1. A fúzió: a k = 3 szinten az 1-es spin a Fibonacci-szabályt adja -/

/-- SU(2)_k: a (= 2j₁) és J (= 2j) összeolvadhat c-vé (= 2j₃). -/
def adm (k J a c : ℕ) : Prop :=
  a ≤ c + J ∧ J ≤ a + c ∧ c ≤ a + J ∧ a + J + c ≤ 2 * k ∧ (a + J + c) % 2 = 0

instance (k J a c : ℕ) : Decidable (adm k J a c) := by unfold adm; infer_instance

/-- Azoknak a fúziós utaknak a száma, amelyek n darab J-ből c össztöltést adnak. -/
def fuz (k J : ℕ) : ℕ → ℕ → ℕ
  | 0, c => if c = 0 then 1 else 0
  | n + 1, c => ∑ a ∈ range (k + 1), if adm k J a c then fuz k J n a else 0

lemma step0 (n : ℕ) : fuz 3 2 (n + 1) 0 = fuz 3 2 n 2 := by
  simp [fuz, adm, sum_range_succ]

lemma step2 (n : ℕ) : fuz 3 2 (n + 1) 2 = fuz 3 2 n 0 + fuz 3 2 n 2 := by
  simp [fuz, adm, sum_range_succ]

/-- **A diagram szabálya horizont-számlálás.** A k = 3 szinten n+1 darab 1-es spinű pont
össztöltés nélküli állapotainak száma F(n), az 1-es össztöltésűeké F(n+1). -/
theorem fusion_fib (n : ℕ) :
    fuz 3 2 (n + 1) 0 = Nat.fib n ∧ fuz 3 2 (n + 1) 2 = Nat.fib (n + 1) := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    refine ⟨by rw [step0, ih.2], ?_⟩
    rw [step2, ih.1, ih.2, Nat.fib_add_two]

/-! ### 2. Melyik szinten? -/

/-- Az 1-es spin kvantumdimenziója a k szinten. -/
noncomputable def dim1 (k : ℕ) : ℝ := 1 + 2 * cos (2 * π / (k + 2))

/-- Az 1/2-es spin kvantumdimenziója a k szinten. -/
noncomputable def dimHalf (k : ℕ) : ℝ := 2 * cos (π / (k + 2))

lemma dimHalf_three : dimHalf 3 = goldenRatio := by
  unfold dimHalf goldenRatio
  have : π / ((3 : ℕ) + 2 : ℝ) = π / 5 := by norm_num
  rw [this, cos_pi_div_five]; ring

lemma dim1_eq (k : ℕ) : dim1 k = dimHalf k ^ 2 - 1 := by
  unfold dim1 dimHalf
  have : 2 * π / ((k : ℝ) + 2) = 2 * (π / (k + 2)) := by ring
  rw [this, cos_two_mul]; ring

lemma dim1_three : dim1 3 = goldenRatio := by
  rw [dim1_eq, dimHalf_three, goldenRatio_sq]; ring

lemma ang_mem (k : ℕ) : π / ((k : ℝ) + 2) ∈ Set.Icc 0 π := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact ⟨by positivity, div_le_self pi_pos.le (by linarith)⟩

lemma ang_inj {k l : ℕ} (h : π / ((k : ℝ) + 2) = π / (l + 2)) : k = l := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have := mul_left_cancel₀ pi_pos.ne' h
  have h2 : (k : ℝ) = l := by linarith
  exact_mod_cast h2

/-- **φ csak a k = 3 szinten jelenik meg** (1/2-es spin). -/
theorem half_golden_iff (k : ℕ) : dimHalf k = goldenRatio ↔ k = 3 := by
  constructor
  · intro h
    rw [← dimHalf_three] at h
    unfold dimHalf at h
    have h' := injOn_cos (ang_mem k) (ang_mem 3) (by linarith)
    exact ang_inj h'
  · rintro rfl; exact dimHalf_three

/-- **φ csak a k = 3 szinten jelenik meg** (1-es spin). -/
theorem one_golden_iff (k : ℕ) : dim1 k = goldenRatio ↔ k = 3 := by
  constructor
  · intro h
    rw [dim1_eq, ← dim1_three, dim1_eq] at h
    have n1 : 0 ≤ dimHalf k := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine mul_nonneg two_pos.le (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
      · have : 0 ≤ π / ((k : ℝ) + 2) := by positivity
        linarith [pi_pos]
      · exact div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)
    have n3 : 0 ≤ dimHalf 3 := by rw [dimHalf_three]; exact goldenRatio_pos.le
    have : dimHalf k = dimHalf 3 := by nlinarith [sq_nonneg (dimHalf k - dimHalf 3)]
    rw [dimHalf_three] at this
    exact (half_golden_iff k).mp this
  · rintro rfl; exact dim1_three

/-- A k = 3 az első szint, ahol az 1-es spin számlálása exponenciálisan nő: k ≤ 2-re a dimenzió ≤ 1. -/
theorem first_level {k : ℕ} (h : k ≤ 2) : dim1 k ≤ 1 := by
  have : cos (2 * π / ((k : ℝ) + 2)) ≤ 0 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast h
    have p := pi_pos
    apply cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold dim1; linarith

/-! ### 3. Az entrópia: ln φ pontonként, állandó, és nincs logaritmusos tag -/

lemma fib_ratio : Tendsto (fun n : ℕ => (Nat.fib n : ℝ) / goldenRatio ^ n) atTop (𝓝 (1 / √5)) := by
  have hq : |goldenConj / goldenRatio| < 1 := by
    have h1 := goldenRatio_pos
    rw [abs_div, abs_of_pos h1, div_lt_one h1, abs_of_neg goldenConj_neg]
    linarith [neg_one_lt_goldenConj, one_lt_goldenRatio]
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).const_sub 1).div_const √5
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have p := pow_pos goldenRatio_pos n
  rw [Real.coe_fib_eq, div_pow]
  field_simp

/-- **Az entrópia pontos alakja.** ln N = (pontok száma)·ln φ − ln(1+φ²) + eltűnő tag. -/
theorem entropy_constant :
    Tendsto (fun n : ℕ => Real.log (fuz 3 2 (n + 1) 0) - (n + 1) * Real.log goldenRatio) atTop
      (𝓝 (-Real.log (1 + goldenRatio ^ 2))) := by
  have s5 : (0 : ℝ) < √5 := by positivity
  have g := goldenRatio_pos
  have h := (fib_ratio.log (by positivity)).sub_const (Real.log goldenRatio)
  have e : Real.log (1 / √5) - Real.log goldenRatio = -Real.log (1 + goldenRatio ^ 2) := by
    have : 1 + goldenRatio ^ 2 = √5 * goldenRatio := by
      have hs : √5 = 2 * goldenRatio - 1 := by unfold goldenRatio; ring
      rw [hs]; nlinarith [goldenRatio_sq]
    rw [this, Real.log_mul s5.ne' g.ne', one_div, Real.log_inv]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have f : (0 : ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hn
  rw [(fusion_fib n).1, Real.log_div f.ne' (pow_pos g n).ne', Real.log_pow]; ring

/-- **Nincs logaritmusos javítás:** a c·ln n tag együtthatója 0 (nem −3/2). -/
theorem no_log_term :
    Tendsto (fun n : ℕ => (Real.log (fuz 3 2 (n + 1) 0) - (n + 1) * Real.log goldenRatio) / Real.log n)
      atTop (𝓝 0) :=
  entropy_constant.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Miért nem próba az 1/4.** Bármilyen d > 1 növekedéshez pontosan egy cellafelület van,
amellyel n·ln d = A/4 minden n-re. Az együttható tehát illesztés, nem jóslat. -/
theorem quarter_is_fit {d : ℝ} (hd : 1 < d) :
    ∃! A₀ : ℝ, 0 < A₀ ∧ ∀ n : ℕ, n * Real.log d = n * A₀ / 4 := by
  refine ⟨4 * Real.log d, ⟨by have := Real.log_pos hd; positivity, fun n => by ring⟩, ?_⟩
  rintro A ⟨-, h⟩
  have := h 1
  push_cast at this; linarith

/-! ### 4. A két horizont -/

/-- A külső és a belső horizont entrópiája (G = c = ħ = 1). -/
noncomputable def Sp (M J : ℝ) : ℝ := 2 * π * (M ^ 2 + √(M ^ 4 - J ^ 2))
noncomputable def Sm (M J : ℝ) : ℝ := 2 * π * (M ^ 2 - √(M ^ 4 - J ^ 2))
/-- A bal és a jobb mozgású szint. -/
def NL (M : ℝ) : ℝ := M ^ 4
def NR (M J : ℝ) : ℝ := M ^ 4 - J ^ 2

/-- S± = 2π(√N_L ± √N_R), és a szintillesztés: N_L − N_R = J², S₊S₋ = (2πJ)². -/
theorem two_horizons {M J : ℝ} (h : J ^ 2 ≤ M ^ 4) :
    Sp M J = 2 * π * (√(NL M) + √(NR M J)) ∧ Sm M J = 2 * π * (√(NL M) - √(NR M J)) ∧
    NL M - NR M J = J ^ 2 ∧ Sp M J * Sm M J = (2 * π * J) ^ 2 := by
  have e : √(NL M) = M ^ 2 := by
    unfold NL; rw [show M ^ 4 = (M ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have q := Real.sq_sqrt (sub_nonneg.mpr h)
  refine ⟨by rw [e]; rfl, by rw [e]; rfl, by unfold NL NR; ring, ?_⟩
  unfold Sp Sm
  linear_combination (-(2 * π) ^ 2) * q

/-- **A két horizont mint boost.** Ha M² = J·cosh η, η ≥ 0, akkor S± = 2πJ·e^(±η). -/
theorem horizon_boost {M J η : ℝ} (hJ : 0 < J) (hη : 0 ≤ η) (h : M ^ 2 = J * Real.cosh η) :
    Sp M J = 2 * π * J * Real.exp η ∧ Sm M J = 2 * π * J * Real.exp (-η) := by
  have s : √(M ^ 4 - J ^ 2) = J * Real.sinh η := by
    have : M ^ 4 - J ^ 2 = (J * Real.sinh η) ^ 2 := by
      rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, h, mul_pow, mul_pow, Real.cosh_sq]; ring
    rw [this]; exact Real.sqrt_sq (mul_nonneg hJ.le (Real.sinh_nonneg_iff.mpr hη))
  unfold Sp Sm
  rw [s, h, Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

/-- Lucas-szám. -/
def luc (n : ℕ) : ℕ := if n = 0 then 2 else Nat.fib (n - 1) + Nat.fib (n + 1)

lemma luc_eq (n : ℕ) : (luc n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  have s5 : (√5 : ℝ) ≠ 0 := by positivity
  rcases n with _ | n
  · simp [luc]; norm_num
  · have h1 := Real.coe_fib_eq n
    have h2 := Real.coe_fib_eq (n + 2)
    simp only [luc, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    push_cast
    rw [h1, h2]
    have a : √5 = goldenRatio - goldenConj := goldenRatio_sub_goldenConj.symm
    have p := goldenRatio_sq
    have q := goldenConj_sq
    have m := goldenRatio_mul_goldenConj
    rw [← add_div, div_eq_iff s5, a]
    linear_combination (goldenRatio ^ n) * (1 - 0) * (-m) * 0 + (goldenRatio ^ n) * m - (goldenConj ^ n) * m

/-- **A Lucas-lyuk szótára.** Ha M² = J·L(2j)/2, akkor S± = 2πJ·φ^(±2j), az összeg 2πJ·L, a különbség
2πJ·√5·F, és a szintillesztés N_L − N_R = J² szó szerint a diagram invariánsa: L² − 5F² = 4. -/
theorem lucas_hole {M J : ℝ} (hJ : 0 < J) (j : ℕ) (h : M ^ 2 = J * luc (2 * j) / 2) :
    Sp M J = 2 * π * J * goldenRatio ^ (2 * j) ∧
    Sm M J = 2 * π * J * (goldenRatio ^ (2 * j))⁻¹ ∧
    Sp M J + Sm M J = 2 * π * J * luc (2 * j) ∧
    Sp M J - Sm M J = 2 * π * J * (√5 * Nat.fib (2 * j)) ∧
    4 * NL M = J ^ 2 * luc (2 * j) ^ 2 ∧ 4 * NR M J = J ^ 2 * (5 * Nat.fib (2 * j) ^ 2) := by
  have g := goldenRatio_pos
  have hc : goldenConj ^ (2 * j) = (goldenRatio ^ (2 * j))⁻¹ := by
    rw [← inv_pow, inv_goldenRatio, neg_pow, pow_mul (-1 : ℝ)]; simp
  have L := luc_eq (2 * j)
  have p := pow_pos g (2 * j)
  have hl : Real.exp (2 * j * Real.log goldenRatio) = goldenRatio ^ (2 * j) := by
    rw [show (2 * j * Real.log goldenRatio : ℝ) = ((2 * j : ℕ) : ℝ) * Real.log goldenRatio by push_cast; ring,
      ← Real.log_pow, Real.exp_log p]
  have b := horizon_boost (M := M) hJ (η := 2 * j * Real.log goldenRatio)
    (by have := (Real.log_pos one_lt_goldenRatio).le; positivity)
    (by rw [h, L, Real.cosh_eq, Real.exp_neg, hl, hc]; ring)
  rw [Real.exp_neg, hl] at b
  have F := Real.coe_fib_eq (2 * j)
  have s5 : (√5 : ℝ) ≠ 0 := by positivity
  have F' : √5 * (Nat.fib (2 * j) : ℝ) = goldenRatio ^ (2 * j) - (goldenRatio ^ (2 * j))⁻¹ := by
    rw [F, hc]; field_simp
  have sq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have nl : 4 * NL M = J ^ 2 * luc (2 * j) ^ 2 := by
    unfold NL; rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, h]; ring
  refine ⟨b.1, b.2, by rw [b.1, b.2, L, hc]; ring, by rw [b.1, b.2, F']; ring, nl, ?_⟩
  have e1 : 5 * (Nat.fib (2 * j) : ℝ) ^ 2 = (√5 * Nat.fib (2 * j)) ^ 2 := by rw [mul_pow, sq5]
  have e2 : NR M J = NL M - J ^ 2 := by unfold NR NL; ring
  have pi1 : goldenRatio ^ (2 * j) * (goldenRatio ^ (2 * j))⁻¹ = 1 := mul_inv_cancel₀ p.ne'
  rw [e2, mul_sub, nl, e1, F', L, hc]
  linear_combination 4 * J ^ 2 * pi1

/-- **Az első egész lépés az arany.** Ha S₊ + S₋ a 2πJ egész m-szerese (vagyis 2M² = mJ), akkor m ≥ 2;
m = 2 az extrém lyuk, és a következő, m = 3, pontosan S₊ = 2πJ·φ². -/
theorem first_integer_step {M J : ℝ} (hJ : 0 < J) (h : 2 * M ^ 2 = 3 * J) :
    Sp M J = 2 * π * J * goldenRatio ^ 2 := by
  have := (lucas_hole (M := M) hJ 1 (by simp [luc]; linarith)).1
  simpa using this

/-- Az egész m csak akkor ad φ-hatványt, ha Lucas-szám. -/
theorem golden_iff_lucas {M J : ℝ} (hJ : 0 < J) {m : ℕ} (hm : 2 ≤ m) (h : M ^ 2 = J * m / 2) (j : ℕ) :
    Sp M J = 2 * π * J * goldenRatio ^ (2 * j) ↔ m = luc (2 * j) := by
  constructor
  · intro hs
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have le : J ^ 2 ≤ M ^ 4 := by
      rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, h]
      have : J ≤ J * m / 2 := by nlinarith
      exact pow_le_pow_left₀ hJ.le this 2
    have pr := (two_horizons le).2.2.2
    have p := pow_pos goldenRatio_pos (2 * j)
    have hc : goldenConj ^ (2 * j) = (goldenRatio ^ (2 * j))⁻¹ := by
      rw [← inv_pow, inv_goldenRatio, neg_pow, pow_mul (-1 : ℝ)]; simp
    have pp : 0 < 2 * π * J := by positivity
    have hsm : Sm M J = 2 * π * J * (goldenRatio ^ (2 * j))⁻¹ := by
      rw [hs] at pr
      have : (2 * π * J * goldenRatio ^ (2 * j)) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      rw [pr]; field_simp
    have sum : Sp M J + Sm M J = 2 * π * J * m := by
      unfold Sp Sm; linear_combination 4 * π * h
    rw [hs, hsm, ← mul_add] at sum
    have := mul_left_cancel₀ pp.ne' sum
    have L := luc_eq (2 * j)
    rw [hc] at L
    exact_mod_cast (this.symm.trans L.symm)
  · rintro rfl
    exact (lucas_hole hJ j h).1

/-! ### 5. Utólag talált: a fémes család és a szintek létrája -/

/-- A fémes arányok: β(a) = (a + √(a²+4))/2; a = 1 az arany, a = 2 a Pell-féle ezüst. -/
noncomputable def bet (a : ℕ) : ℝ := (a + √((a : ℝ) ^ 2 + 4)) / 2

lemma dim1_six : dim1 6 = bet 2 := by
  have e : 2 * π / ((6 : ℕ) + 2 : ℝ) = π / 4 := by push_cast; ring
  have r : √(((2 : ℕ) : ℝ) ^ 2 + 4) = 2 * √2 := by
    rw [show (((2 : ℕ) : ℝ) ^ 2 + 4) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold dim1 bet
  rw [e, cos_pi_div_four, r]; push_cast; ring

lemma bet_one : bet 1 = goldenRatio := by
  unfold bet goldenRatio; norm_num

lemma dim1_lt (k : ℕ) : dim1 k < 3 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p := pi_pos
  have h0 : 0 < 2 * π / ((k : ℝ) + 2) := by positivity
  have h1 : 2 * π / ((k : ℝ) + 2) ≤ π := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have := strictAntiOn_cos (Set.left_mem_Icc.mpr p.le) ⟨h0.le, h1⟩ h0
  rw [cos_zero] at this
  unfold dim1; linarith

lemma dim1_inj {k l : ℕ} (h : dim1 k = dim1 l) : k = l := by
  have mem : ∀ n : ℕ, 2 * π / ((n : ℝ) + 2) ∈ Set.Icc 0 π := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have p := pi_pos
    exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  unfold dim1 at h
  have h' := injOn_cos (mem k) (mem l) (by linarith)
  apply ang_inj
  have e : ∀ n : ℕ, π / ((n : ℝ) + 2) = 2 * π / (n + 2) / 2 := fun n => by ring
  rw [e, e, h']

/-- **A fémes családból pontosan kettő van a létrán:** az 1-es spin kvantumdimenziója akkor és csak
akkor fémes arány, ha a = 1 és k = 3 (arany), vagy a = 2 és k = 6 (Pell). -/
theorem metallic_levels {a k : ℕ} (ha : 1 ≤ a) :
    dim1 k = bet a ↔ (a = 1 ∧ k = 3) ∨ (a = 2 ∧ k = 6) := by
  constructor
  · intro h
    have lt := dim1_lt k
    have a3 : a < 3 := by
      by_contra hc
      have h3 : (3 : ℝ) ≤ a := by exact_mod_cast not_lt.mp hc
      have : (a : ℝ) ≤ √((a : ℝ) ^ 2 + 4) := Real.le_sqrt_of_sq_le (by linarith)
      have : (a : ℝ) ≤ bet a := by unfold bet; linarith
      linarith
    interval_cases a
    · left; exact ⟨rfl, (one_golden_iff k).mp (by rw [h, bet_one])⟩
    · right; exact ⟨rfl, dim1_inj (by rw [h, dim1_six])⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [dim1_three, bet_one]
    · exact dim1_six

end Horizont

#print axioms Horizont.fusion_fib
#print axioms Horizont.half_golden_iff
#print axioms Horizont.one_golden_iff
#print axioms Horizont.first_level
#print axioms Horizont.entropy_constant
#print axioms Horizont.no_log_term
#print axioms Horizont.quarter_is_fit
#print axioms Horizont.two_horizons
#print axioms Horizont.horizon_boost
#print axioms Horizont.lucas_hole
#print axioms Horizont.first_integer_step
#print axioms Horizont.golden_iff_lucas
#print axioms Horizont.metallic_levels
