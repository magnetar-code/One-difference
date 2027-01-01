import Mathlib

/-!
# Egység-tétel: egy különbség, két irány, egy invariáns – egy és ugyanaz

Molnár Gábor elmélete. Formális bizonyítás Lean 4 + Mathlib alatt.
A dokumentum tétele x, y egész számokra:

1. invariáns:            x² − 5y² = 4  vagy  x² − 5y² = −4
2. két irány:            (x + y·√5)/2 = ±φᵏ  valamilyen k egészre
3. különbség és összeg:  |x| = L(n)  és  |y| = F(n)  valamilyen n ≥ 0-ra

Itt:  1 ⇔ 3 = `Egyseg.egyseg_Z`,   2 ⇔ 3 = `Egyseg.ketirany_Z`.
A Fibonacci-sor a Mathlib `Nat.fib`-je, φ és ψ a Mathlib aranymetszése
(`Real.goldenRatio`, `Real.goldenConj`), a Binet-képlet a Mathlib `Real.coe_fib_eq` tétele.
-/

namespace Egyseg

open Nat (fib)

/-- A Lucas-sor: a két irány összege, L(n) = φⁿ + ψⁿ. -/
def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n + 2) => luc n + luc (n + 1)

lemma luc_add_two (n : ℕ) : luc (n + 2) = luc n + luc (n + 1) := rfl

/-! ## I. A φ-lépés koordinátákban -/

/-- Szorzás φ-vel: 2·L(m+1) = L(m) + 5·F(m)  és  2·F(m+1) = L(m) + F(m). -/
theorem up : ∀ m : ℕ, 2 * luc (m + 1) = luc m + 5 * fib m ∧
    2 * fib (m + 1) = luc m + fib m
  | 0 => by decide
  | 1 => by decide
  | (m + 2) => by
    have a : 2 * luc (m + 2) = luc (m + 1) + 5 * fib (m + 1) ∧
        2 * fib (m + 2) = luc (m + 1) + fib (m + 1) := up (m + 1)
    have b := up m
    have e1 : luc (m + 2 + 1) = luc (m + 1) + luc (m + 2) := luc_add_two (m + 1)
    have e2 : fib (m + 2 + 1) = fib (m + 1) + fib (m + 2) := Nat.fib_add_two
    have e3 : luc (m + 2) = luc m + luc (m + 1) := luc_add_two m
    have e4 : fib (m + 2) = fib m + fib (m + 1) := Nat.fib_add_two
    omega

/-! ## II. Az invariáns, és hogy a lépés megfordítja az előjelét -/

/-- Az invariáns természetes számokra: x² − 5y² = ±4. -/
def Sol (x y : ℕ) : Prop := x * x = 5 * (y * y) + 4 ∨ x * x + 4 = 5 * (y * y)

/-- Kulcs-azonosság: ha (x, y) az (a, b) φ-szerese, akkor
x² + a² = 5y² + 5b², vagyis x² − 5y² = −(a² − 5b²). -/
theorem key {x y a b : ℕ} (hx : 2 * x = a + 5 * b) (hy : 2 * y = a + b) :
    x * x + a * a = 5 * (y * y) + 5 * (b * b) := by
  have h1 : 4 * (x * x) = (a + 5 * b) * (a + 5 * b) := by rw [← hx]; ring
  have h2 : 4 * (y * y) = (a + b) * (a + b) := by rw [← hy]; ring
  nlinarith [h1, h2]

/-- 3 ⇒ 1 az előjellel együtt:  L(n)² − 5F(n)² = 4·(−1)ⁿ. -/
theorem inv_sign : ∀ n : ℕ,
    (n % 2 = 0 → luc n * luc n = 5 * (fib n * fib n) + 4) ∧
    (n % 2 = 1 → luc n * luc n + 4 = 5 * (fib n * fib n))
  | 0 => by decide
  | (n + 1) => by
    have ih := inv_sign n
    obtain ⟨u1, u2⟩ := up n
    have k := key u1 u2
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith [ih.1 h]⟩
    · exact ⟨fun _ => by linarith [ih.2 h], fun h' => absurd h' (by omega)⟩

theorem lucfib_sol (n : ℕ) : Sol (luc n) (fib n) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact Or.inl ((inv_sign n).1 h)
  · exact Or.inr ((inv_sign n).2 h)

/-! ## III. 1 ⇒ 3: leszállás a zsugorodó irány mentén -/

theorem bounds {x y : ℕ} (hy : 2 ≤ y) (h : Sol x y) : y < x ∧ x < 3 * y := by
  constructor
  · by_contra hc
    push Not at hc
    have := Nat.mul_le_mul hc hc
    rcases h with h | h <;> nlinarith
  · by_contra hc
    push Not at hc
    have := Nat.mul_le_mul hc hc
    rcases h with h | h <;> nlinarith

/-- Egy lépés φ⁻¹-gyel: (x, y) ↦ (a, b) = ((5y − x)/2, (x − y)/2). -/
theorem step {x y : ℕ} (hy : 2 ≤ y) (hs : Sol x y) :
    ∃ a b, 2 * x = a + 5 * b ∧ 2 * y = a + b ∧ b < y := by
  obtain ⟨B1, B2⟩ := bounds hy hs
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' x <;>
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' y <;> subst hk hj
  · exact ⟨5 * j - k, k - j, by omega, by omega, by omega⟩
  · exfalso; rcases hs with h | h <;> ring_nf at h <;> omega
  · exfalso; rcases hs with h | h <;> ring_nf at h <;> omega
  · exact ⟨5 * j + 2 - k, k - j, by omega, by omega, by omega⟩

theorem descent : ∀ y x : ℕ, Sol x y → ∃ n, x = luc n ∧ y = fib n := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x hs
    rcases Nat.lt_or_ge y 2 with hy | hy
    · interval_cases y
      · refine ⟨0, ?_, rfl⟩
        rcases hs with h | h
        · have : x * x = 2 * 2 := by omega
          exact Nat.mul_self_inj.mp this
        · omega
      · rcases hs with h | h
        · have : x * x = 3 * 3 := by omega
          exact ⟨2, Nat.mul_self_inj.mp this, rfl⟩
        · have : x * x = 1 * 1 := by omega
          exact ⟨1, Nat.mul_self_inj.mp this, rfl⟩
    · obtain ⟨a, b, hx, hy', hb⟩ := step hy hs
      have k := key hx hy'
      have hs' : Sol a b := by
        rcases hs with h | h
        · right; linarith
        · left; linarith
      obtain ⟨m, rfl, rfl⟩ := ih b hb a hs'
      obtain ⟨u1, u2⟩ := up m
      exact ⟨m + 1, by omega, by omega⟩

/-- 1 ⇔ 3 természetes számokra. -/
theorem egyseg_nat (x y : ℕ) : Sol x y ↔ ∃ n, x = luc n ∧ y = fib n := by
  constructor
  · exact descent y x
  · rintro ⟨n, rfl, rfl⟩
    exact lucfib_sol n

/-- **1 ⇔ 3** egész számokra, előjelekkel: a dokumentum tételének első része. -/
theorem egyseg_Z (x y : ℤ) :
    (x * x - 5 * (y * y) = 4 ∨ x * x - 5 * (y * y) = -4) ↔
    ∃ n, x.natAbs = luc n ∧ y.natAbs = fib n := by
  rw [← egyseg_nat, Sol]
  have hx : (x.natAbs : ℤ) * x.natAbs = x * x := by
    rw [Int.natCast_natAbs, abs_mul_abs_self]
  have hy : (y.natAbs : ℤ) * y.natAbs = y * y := by
    rw [Int.natCast_natAbs, abs_mul_abs_self]
  generalize x.natAbs = u at hx ⊢
  generalize y.natAbs = v at hy ⊢
  constructor <;> rintro (h | h)
  · left; zify; linarith
  · right; zify; linarith
  · left; zify at h; linarith
  · right; zify at h; linarith

/-! ## IV. A két irány a valós számok között: φ és ψ -/

open Real

/-- A két irány három alapösszefüggése (Mathlib). -/
theorem osszeg : goldenRatio + goldenConj = 1 := goldenRatio_add_goldenConj
theorem szorzat : goldenRatio * goldenConj = -1 := goldenRatio_mul_goldenConj
theorem kulonbseg : goldenRatio - goldenConj = √5 := goldenRatio_sub_goldenConj

theorem up_R (m : ℕ) :
    2 * (luc (m + 1) : ℝ) = luc m + 5 * fib m ∧
    2 * (fib (m + 1) : ℝ) = luc m + fib m := by
  obtain ⟨h1, h2⟩ := up m
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- φⁿ = (L(n) + F(n)·√5)/2 -/
theorem phi_pow : ∀ n : ℕ, goldenRatio ^ n = ((luc n : ℝ) + fib n * √5) / 2
  | 0 => by norm_num [luc]
  | (n + 1) => by
    obtain ⟨h1, h2⟩ := up_R n
    have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    have eL : (luc (n + 1) : ℝ) = (luc n + 5 * fib n) / 2 := by linarith
    have eF : (fib (n + 1) : ℝ) = (luc n + fib n) / 2 := by linarith
    rw [pow_succ, phi_pow n, eL, eF]
    unfold Real.goldenRatio
    linear_combination (fib n : ℝ) / 4 * hs

/-- ψⁿ = (L(n) − F(n)·√5)/2 -/
theorem psi_pow : ∀ n : ℕ, goldenConj ^ n = ((luc n : ℝ) - fib n * √5) / 2
  | 0 => by norm_num [luc]
  | (n + 1) => by
    obtain ⟨h1, h2⟩ := up_R n
    have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    have eL : (luc (n + 1) : ℝ) = (luc n + 5 * fib n) / 2 := by linarith
    have eF : (fib (n + 1) : ℝ) = (luc n + fib n) / 2 := by linarith
    rw [pow_succ, psi_pow n, eL, eF]
    unfold Real.goldenConj
    linear_combination (fib n : ℝ) / 4 * hs

/-- Binet: az összeg L(n) = φⁿ + ψⁿ, a különbség F(n) = (φⁿ − ψⁿ)/√5. -/
theorem binet_L (n : ℕ) : (luc n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  rw [phi_pow, psi_pow]; ring

theorem binet_F (n : ℕ) : (fib n : ℝ) = (goldenRatio ^ n - goldenConj ^ n) / √5 :=
  coe_fib_eq n

/-- A negatív kitevő:  φ⁻ⁿ = (−ψ)ⁿ. -/
theorem inv_phi_pow (n : ℕ) : (goldenRatio ^ n)⁻¹ = (-goldenConj) ^ n := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_pow, mul_neg, goldenRatio_mul_goldenConj, neg_neg, one_pow]

theorem neg_pow_cases (r : ℝ) (n : ℕ) : (-r) ^ n = r ^ n ∨ (-r) ^ n = -r ^ n := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl (h.neg_pow r)
  · exact Or.inr (h.neg_pow r)

/-! ## V. A koordináták egyértelműek, mert √5 irracionális -/

theorem irr5 : Irrational (√5) := by
  have := Nat.prime_five.irrational_sqrt
  simpa using this

theorem coord_unique {a b c d : ℤ} (h : (a : ℝ) + b * √5 = c + d * √5) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    have hne' : ((d : ℝ) - b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne)
    have e : √5 = ((a - c : ℤ) : ℝ) / ((d - b : ℤ) : ℝ) := by
      push_cast
      field_simp
      linarith
    exact (irrational_iff_ne_rational _).mp irr5 (a - c) (d - b)
      (sub_ne_zero.mpr (Ne.symm hne)) e
  subst hbd
  refine ⟨?_, rfl⟩
  have : (a : ℝ) = c := by linarith
  exact_mod_cast this

/-! ## VI. 2 ⇔ 3: a két irány hatványai pontosan a Lucas–Fibonacci-párok -/

/-- Az (x + y·√5)/2 szám. -/
noncomputable def coord (x y : ℤ) : ℝ := ((x : ℝ) + y * √5) / 2

/-- ψ-alak: (x + y√5)/2 ∈ {φⁿ, −φⁿ, ψⁿ, −ψⁿ}. -/
theorem ketirany_psi (x y : ℤ) :
    (∃ n : ℕ, coord x y = goldenRatio ^ n ∨ coord x y = -goldenRatio ^ n ∨
      coord x y = goldenConj ^ n ∨ coord x y = -goldenConj ^ n) ↔
    ∃ n, x.natAbs = luc n ∧ y.natAbs = fib n := by
  constructor
  · rintro ⟨n, hq⟩
    refine ⟨n, ?_⟩
    simp only [coord, phi_pow, psi_pow] at hq
    rcases hq with hq | hq | hq | hq
    · obtain ⟨rfl, rfl⟩ := coord_unique (a := x) (b := y) (c := (luc n : ℤ))
        (d := (fib n : ℤ)) (by push_cast; linarith)
      simp
    · obtain ⟨rfl, rfl⟩ := coord_unique (a := x) (b := y) (c := -(luc n : ℤ))
        (d := -(fib n : ℤ)) (by push_cast; linarith)
      simp
    · obtain ⟨rfl, rfl⟩ := coord_unique (a := x) (b := y) (c := (luc n : ℤ))
        (d := -(fib n : ℤ)) (by push_cast; linarith)
      simp
    · obtain ⟨rfl, rfl⟩ := coord_unique (a := x) (b := y) (c := -(luc n : ℤ))
        (d := (fib n : ℤ)) (by push_cast; linarith)
      simp
  · rintro ⟨n, hx, hy⟩
    refine ⟨n, ?_⟩
    simp only [coord, phi_pow, psi_pow]
    rcases Int.natAbs_eq x with ex | ex <;> rcases Int.natAbs_eq y with ey | ey <;>
      rw [ex, ey, hx, hy] <;> push_cast
    · left; ring
    · right; right; left; ring
    · right; right; right; ring
    · right; left; ring

/-- **2 ⇔ 3**, a dokumentum alakjában: (x + y√5)/2 = ±φᵏ valamilyen k egészre. -/
theorem ketirany_Z (x y : ℤ) :
    (∃ k : ℤ, coord x y = goldenRatio ^ k ∨ coord x y = -goldenRatio ^ k) ↔
    ∃ n, x.natAbs = luc n ∧ y.natAbs = fib n := by
  rw [← ketirany_psi]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ⟨n, ?_⟩
      simp only [zpow_natCast] at hk
      rcases hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
    · refine ⟨n, ?_⟩
      simp only [zpow_neg, zpow_natCast, inv_phi_pow] at hk
      rcases neg_pow_cases goldenConj n with e | e <;> rw [e] at hk
      · rcases hk with hk | hk
        · exact Or.inr (Or.inr (Or.inl hk))
        · exact Or.inr (Or.inr (Or.inr hk))
      · rcases hk with hk | hk
        · exact Or.inr (Or.inr (Or.inr hk))
        · right; right; left; rw [hk]; ring
  · rintro ⟨n, h | h | h | h⟩
    · exact ⟨n, Or.inl (by simpa using h)⟩
    · exact ⟨n, Or.inr (by simpa using h)⟩
    · refine ⟨-n, ?_⟩
      simp only [zpow_neg, zpow_natCast, inv_phi_pow]
      rcases neg_pow_cases goldenConj n with e | e <;> rw [e]
      · exact Or.inl h
      · right; rw [h]; ring
    · refine ⟨-n, ?_⟩
      simp only [zpow_neg, zpow_natCast, inv_phi_pow]
      rcases neg_pow_cases goldenConj n with e | e <;> rw [e]
      · exact Or.inr h
      · exact Or.inl h

/-! ## VIII. A diagram: a leszállás képe

A Molnár-diagramon a v szám az m-edik fordulaton áll, ha F(m) ≤ v < F(m+1),
és a szöge θ(v) = 360°·(v − F(m))/F(m−1).  Ez a rész azt bizonyítja, hogy a
Lucas-pont és a kettőzés szöge pontosan a leszállás lépésaránya, a cikcakk
oldala pontosan az invariáns előjele, a tükör pedig a φ³. -/

/-- A v szám az m-edik fordulaton áll: F(m) ≤ v < F(m+1). -/
def OnTurn (v m : ℕ) : Prop := fib m ≤ v ∧ v < fib (m + 1)

/-- A szög az m-edik fordulaton: θ = 360°·(v − F(m))/F(m−1). -/
noncomputable def theta (v m : ℕ) : ℝ := 360 * ((v : ℝ) - fib m) / fib (m - 1)

/-- Minden szám legfeljebb egy fordulaton áll. -/
theorem turn_unique {v m m' : ℕ} (h : OnTurn v m) (h' : OnTurn v m') : m = m' := by
  unfold OnTurn at h h'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := Nat.fib_mono (show m + 1 ≤ m' by omega)
    omega
  · have := Nat.fib_mono (show m' + 1 ≤ m by omega)
    omega

/-- L(k+1) = F(k+2) + F(k). -/
theorem luc_succ_eq : ∀ k : ℕ, luc (k + 1) = fib (k + 2) + fib k
  | 0 => by decide
  | 1 => by decide
  | (k + 2) => by
    have a : luc (k + 2) = fib (k + 3) + fib (k + 1) := luc_succ_eq (k + 1)
    have b := luc_succ_eq k
    have e1 : luc (k + 2 + 1) = luc (k + 1) + luc (k + 2) := luc_add_two (k + 1)
    have e2 : fib (k + 2 + 2) = fib (k + 2) + fib (k + 3) := Nat.fib_add_two
    have e3 : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
    omega

/-- A leszállás egy lépése a Lucas–Fibonacci-páron: (L(k+1) − F(k+1))/2 = F(k). -/
theorem descent_y (k : ℕ) : luc (k + 1) = fib (k + 1) + 2 * fib k := by
  have h := luc_succ_eq k
  have e : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  omega

/-- A Lucas-pont a saját fordulatán áll (n = k + 1 ≥ 3, vagyis y = F(n) ≥ 2). -/
theorem luc_onTurn (k : ℕ) (hk : 2 ≤ k) : OnTurn (luc (k + 1)) (k + 2) := by
  have h := luc_succ_eq k
  have e : fib (k + 2 + 1) = fib (k + 1) + fib (k + 2) := Nat.fib_add_two
  have lt : fib k < fib (k + 1) := Nat.fib_lt_fib_succ hk
  unfold OnTurn
  constructor <;> omega

/-- A kettőzés ugyanazon a fordulaton áll. -/
theorem two_fib_onTurn (k : ℕ) (hk : 2 ≤ k) : OnTurn (2 * fib (k + 1)) (k + 2) := by
  have e1 : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  have e2 : fib (k + 2 + 1) = fib (k + 1) + fib (k + 2) := Nat.fib_add_two
  have lt1 : fib k < fib (k + 1) := Nat.fib_lt_fib_succ hk
  have lt2 : fib (k + 1) < fib (k + 2) := Nat.fib_lt_fib_succ (by omega)
  unfold OnTurn
  constructor <;> omega

lemma fib_succ_pos (k : ℕ) : (0 : ℝ) < fib (k + 1) := by
  exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)

/-- **A Lucas-pont szöge a leszállás aránya:**
θ(L(n)) = 360°·F(n−1)/F(n) = 360°·y′/y, ahol y′ = (x − y)/2. -/
theorem theta_luc (k : ℕ) :
    theta (luc (k + 1)) (k + 2) = 360 * (fib k : ℝ) / fib (k + 1) := by
  unfold theta
  rw [show k + 2 - 1 = k + 1 by omega, luc_succ_eq k]
  push_cast
  ring

/-- Ugyanez az invariáns koordinátáival: θ(x) = 180°·(x/y − 1). -/
theorem theta_luc' (k : ℕ) :
    theta (luc (k + 1)) (k + 2) = 180 * ((luc (k + 1) : ℝ) / fib (k + 1) - 1) := by
  rw [theta_luc]
  have hF := (fib_succ_pos k).ne'
  have h : (luc (k + 1) : ℝ) = fib (k + 1) + 2 * fib k := by exact_mod_cast descent_y k
  rw [h]
  field_simp
  ring

/-- A kettőzés szöge két leszálló lépés aránya: θ(2F(n)) = 360°·(F(n) − F(n−1))/F(n). -/
theorem theta_two_fib (k : ℕ) :
    theta (2 * fib (k + 1)) (k + 2) = 360 * ((fib (k + 1) : ℝ) - fib k) / fib (k + 1) := by
  unfold theta
  have e : (fib (k + 2) : ℝ) = fib k + fib (k + 1) := by exact_mod_cast Nat.fib_add_two
  rw [show k + 2 - 1 = k + 1 by omega, e]
  push_cast
  ring

/-- A tükör: a két szög összege 360°, mert y′ + y″ = y. -/
theorem mirror_360 (k : ℕ) :
    theta (luc (k + 1)) (k + 2) + theta (2 * fib (k + 1)) (k + 2) = 360 := by
  rw [theta_luc, theta_two_fib]
  have hF := (fib_succ_pos k).ne'
  field_simp
  ring

/-- A kilengés a Lucas-sugártól: θ(L(n)) − 360°/φ = 360°·ψⁿ/F(n). -/
theorem dev_luc (k : ℕ) :
    theta (luc (k + 1)) (k + 2) - 360 / goldenRatio =
      360 * goldenConj ^ (k + 1) / fib (k + 1) := by
  have hF := (fib_succ_pos k).ne'
  have h := goldenConj_mul_fib_succ_add_fib k
  have c : 360 * (fib k : ℝ) / fib (k + 1) * fib (k + 1) = 360 * fib k := by
    field_simp
  rw [theta_luc, div_eq_mul_inv 360 goldenRatio, inv_goldenRatio, eq_div_iff hF]
  linear_combination c + 360 * h

/-- Ugyanez az invariánssal: θ(x) − 360°/φ = 180°·(x² − 5y²)/(y·(x + y√5)). -/
theorem dev_invariant (k : ℕ) :
    theta (luc (k + 1)) (k + 2) - 360 / goldenRatio =
      180 * (((luc (k + 1) : ℝ)) ^ 2 - 5 * (fib (k + 1) : ℝ) ^ 2) /
        ((fib (k + 1) : ℝ) * ((luc (k + 1) : ℝ) + fib (k + 1) * √5)) := by
  rw [dev_luc]
  have hF := fib_succ_pos k
  have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hL : (0 : ℝ) ≤ luc (k + 1) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (luc (k + 1) : ℝ) + fib (k + 1) * √5 := by positivity
  rw [psi_pow]
  field_simp
  linear_combination (-360 * (fib (k + 1) : ℝ) ^ 2) * hs

/-- **A cikcakk oldala az invariáns előjele:** a Lucas-pont pontosan akkor van a
sugár fölött, ha L(n)² − 5F(n)² = +4. -/
theorem side_eq_invariant (k : ℕ) :
    0 < theta (luc (k + 1)) (k + 2) - 360 / goldenRatio ↔
      luc (k + 1) * luc (k + 1) = 5 * (fib (k + 1) * fib (k + 1)) + 4 := by
  rw [dev_luc]
  have hF := fib_succ_pos k
  rcases Nat.even_or_odd (k + 1) with he | ho
  · have hp : 0 < goldenConj ^ (k + 1) := he.pow_pos goldenConj_ne_zero
    constructor
    · intro _
      exact (inv_sign (k + 1)).1 (Nat.even_iff.mp he)
    · intro _
      positivity
  · have hp : goldenConj ^ (k + 1) < 0 := ho.pow_neg goldenConj_neg
    constructor
    · intro h
      exfalso
      have : 360 * goldenConj ^ (k + 1) / (fib (k + 1) : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hF
      linarith
    · intro h
      exfalso
      have := (inv_sign (k + 1)).2 (Nat.odd_iff.mp ho)
      omega

/-- A nagyító: θ-eltérés·φ²ⁿ = (−1)ⁿ·360°·φⁿ/F(n), határértéke ±360°·√5. -/
theorem magnified (k : ℕ) :
    (theta (luc (k + 1)) (k + 2) - 360 / goldenRatio) * goldenRatio ^ (2 * (k + 1)) =
      (-1) ^ (k + 1) * 360 * goldenRatio ^ (k + 1) / fib (k + 1) := by
  rw [dev_luc]
  have key : goldenConj ^ (k + 1) * goldenRatio ^ (k + 1) = (-1) ^ (k + 1) := by
    rw [← mul_pow, goldenConj_mul_goldenRatio]
  calc 360 * goldenConj ^ (k + 1) / (fib (k + 1) : ℝ) * goldenRatio ^ (2 * (k + 1))
      = 360 * (goldenConj ^ (k + 1) * goldenRatio ^ (k + 1)) * goldenRatio ^ (k + 1) /
          (fib (k + 1) : ℝ) := by ring
    _ = (-1) ^ (k + 1) * 360 * goldenRatio ^ (k + 1) / fib (k + 1) := by rw [key]; ring

/-- **A tükör a φ³:** 2·F(n) + L(n) = F(n+3), és φ³ = 2 + √5. -/
theorem mirror_phi3 : ∀ n : ℕ, 2 * fib n + luc n = fib (n + 3)
  | 0 => by decide
  | 1 => by decide
  | (n + 2) => by
    have a : 2 * fib (n + 1) + luc (n + 1) = fib (n + 4) := mirror_phi3 (n + 1)
    have b := mirror_phi3 n
    have e1 : luc (n + 2) = luc n + luc (n + 1) := luc_add_two n
    have e2 : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two
    have e3 : fib (n + 2 + 3) = fib (n + 3) + fib (n + 4) := Nat.fib_add_two
    omega

theorem phi_cube : goldenRatio ^ 3 = 2 + √5 := by
  rw [phi_pow]
  norm_num [luc]
  ring

/-! ## IX. Általánosítás: x² = a·x + b, b = ±1

A szabály két iránya α, β = (a ± √D)/2, ahol D = a² + 4b.  A különbség-sor
U(n) = (αⁿ − βⁿ)/(α − β), az összeg-sor V(n) = αⁿ + βⁿ.  A tétel: az
X² − D·Y² = ±4 egyenlet egész megoldásai előjeltől eltekintve pontosan a
(V(n), U(n)) párok, ha b = 1 (minden a ≥ 1), vagy b = −1 és a ≥ 4.  Az
egyetlen kivétel a valós, egységnyi szorzatú szabályok közül x² = 3x − 1:
ez a Fibonacci-szabály két lépésben (V(n) = L(2n), U(n) = F(2n)). -/

/-- Az általános különbség-sor. -/
def Ug (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a * Ug a b (n + 1) + b * Ug a b n

/-- Az általános összeg-sor. -/
def Vg (a b : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | (n + 2) => a * Vg a b (n + 1) + b * Vg a b n

/-- Az α-lépés koordinátákban: 2V(n+1) = a·V(n) + D·U(n), 2U(n+1) = V(n) + a·U(n). -/
theorem upG (a b : ℤ) : ∀ n : ℕ,
    2 * Vg a b (n + 1) = a * Vg a b n + (a ^ 2 + 4 * b) * Ug a b n ∧
    2 * Ug a b (n + 1) = Vg a b n + a * Ug a b n
  | 0 => by constructor <;> simp [Ug, Vg, mul_comm]
  | 1 => by constructor <;> simp [Ug, Vg] <;> ring
  | (n + 2) => by
    have h12 := upG a b (n + 1)
    have h1 : 2 * Vg a b (n + 2) = a * Vg a b (n + 1) + (a ^ 2 + 4 * b) * Ug a b (n + 1) :=
      h12.1
    have h2 : 2 * Ug a b (n + 2) = Vg a b (n + 1) + a * Ug a b (n + 1) := h12.2
    obtain ⟨h3, h4⟩ := upG a b n
    have eV3 : Vg a b (n + 2 + 1) = a * Vg a b (n + 2) + b * Vg a b (n + 1) := rfl
    have eU3 : Ug a b (n + 2 + 1) = a * Ug a b (n + 2) + b * Ug a b (n + 1) := rfl
    have eV2 : Vg a b (n + 2) = a * Vg a b (n + 1) + b * Vg a b n := rfl
    have eU2 : Ug a b (n + 2) = a * Ug a b (n + 1) + b * Ug a b n := rfl
    constructor
    · linear_combination 2 * eV3 - (a ^ 2 + 4 * b) * eU2 + a * h1 + b * h3 - a * eV2
    · linear_combination 2 * eU3 + a * h2 + b * h4 - eV2 - a * eU2

/-- Általános kulcs-azonosság: az α-lépés az invariánst −b-szeresére változtatja. -/
theorem keyG {a b X Y X' Y' : ℤ} (hx : 2 * X = a * X' + (a ^ 2 + 4 * b) * Y')
    (hy : 2 * Y = X' + a * Y') :
    X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2 = -b * (X' ^ 2 - (a ^ 2 + 4 * b) * Y' ^ 2) := by
  have h4 : 4 * (X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2) =
      4 * (-b * (X' ^ 2 - (a ^ 2 + 4 * b) * Y' ^ 2)) := by
    linear_combination (2 * X + a * X' + (a ^ 2 + 4 * b) * Y') * hx -
      (a ^ 2 + 4 * b) * (2 * Y + X' + a * Y') * hy
  linarith

/-- Az általános invariáns: V(n)² − D·U(n)² = 4·(−b)ⁿ. -/
theorem invG (a b : ℤ) : ∀ n : ℕ,
    Vg a b n ^ 2 - (a ^ 2 + 4 * b) * Ug a b n ^ 2 = 4 * (-b) ^ n
  | 0 => by simp [Ug, Vg]
  | (n + 1) => by
    obtain ⟨h1, h2⟩ := upG a b n
    rw [keyG h1 h2, invG a b n, pow_succ]
    ring

/-- A leszállás általánosan: minden nemnegatív megoldás egy (V(n), U(n)) pár. -/
theorem descentG (a b : ℤ) (ha : 1 ≤ a) (hb : b = 1 ∨ (b = -1 ∧ 4 ≤ a)) :
    ∀ (k : ℕ) (X Y : ℤ), Y.toNat = k → 0 ≤ X → 0 ≤ Y →
      (X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2 = 4 ∨ X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2 = -4) →
      ∃ n, X = Vg a b n ∧ Y = Ug a b n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X Y hk hX hY hs
  have hbb : b * b = 1 := by rcases hb with rfl | ⟨rfl, _⟩ <;> norm_num
  rcases lt_or_ge Y 2 with hY2 | hY2
  · interval_cases Y
    · -- Y = 0: X = 2
      refine ⟨0, ?_, by simp [Ug]⟩
      have h0 : (X - 2) * (X + 2) = 0 := by
        rcases hs with h | h
        · linear_combination h
        · nlinarith [sq_nonneg X]
      rcases mul_eq_zero.mp h0 with h | h
      · simp [Vg]; linarith
      · linarith
    · -- Y = 1
      rcases hb with rfl | ⟨rfl, ha4⟩
      · rcases hs with h | h
        · -- X² = a² + 8: csak a = 1, X = 3
          have hXa : a < X := by nlinarith
          have ha3 : a ≤ 3 := by nlinarith
          have hX4 : X ≤ 4 := by nlinarith
          interval_cases a <;> interval_cases X <;>
            first
            | (norm_num at h; done)
            | exact ⟨2, by simp [Vg], by simp [Ug]⟩
        · -- X² = a²: X = a
          have h0 : (X - a) * (X + a) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h0 with h' | h'
          · exact ⟨1, by simp [Vg]; linarith, by simp [Ug]⟩
          · linarith
      · rcases hs with h | h
        · -- X² = a²: X = a
          have h0 : (X - a) * (X + a) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h0 with h' | h'
          · exact ⟨1, by simp [Vg]; linarith, by simp [Ug]⟩
          · linarith
        · -- X² = a² − 8: a ≥ 4-re nincs megoldás
          exfalso
          have hXa : X < a := by nlinarith
          have ha4' : a ≤ 4 := by nlinarith
          have hX3 : X ≤ 3 := by linarith
          interval_cases a
          interval_cases X <;> norm_num at h
  · -- Y ≥ 2: egy lépés lefelé
    have hev : Even ((X - a * Y) * (X + a * Y)) := by
      rcases hs with h | h
      · exact ⟨2 * b * Y ^ 2 + 2, by linear_combination h⟩
      · exact ⟨2 * b * Y ^ 2 - 2, by linear_combination h⟩
    have hpar : Even (X - a * Y) := by
      rcases Int.even_or_odd (X - a * Y) with he | ho
      · exact he
      · exfalso
        have ho2 : Odd (X + a * Y) := by
          have e : X + a * Y = (X - a * Y) + 2 * (a * Y) := by ring
          rw [e]
          exact ho.add_even (even_two_mul _)
        exact (Int.not_even_iff_odd.mpr (ho.mul ho2)) hev
    obtain ⟨r, hr⟩ := hpar
    set X' := 2 * Y - a * b * r with hX'
    set Y' := b * r with hY'
    have hx : 2 * X = a * X' + (a ^ 2 + 4 * b) * Y' := by
      rw [hX', hY']; linear_combination 2 * hr - 4 * r * hbb
    have hy : 2 * Y = X' + a * Y' := by rw [hX', hY']; ring
    have hY4 : 4 ≤ Y * Y := by nlinarith
    have har : a * X - a ^ 2 * Y = 2 * (a * r) := by linear_combination a * hr
    -- az egyenlőtlenségek: 0 ≤ Y' < Y és 0 ≤ X'
    have hineq : 0 ≤ Y' ∧ Y' < Y ∧ 0 ≤ X' := by
      rcases hb with rfl | ⟨rfl, ha4⟩
      · simp only [hY', hX', one_mul, mul_one]
        have haY : 4 ≤ a * (Y * Y) := by nlinarith
        refine ⟨?_, ?_, ?_⟩
        · by_contra hc
          push Not at hc
          have : X * X < (a * Y) * (a * Y) := mul_self_lt_mul_self hX (by linarith)
          rcases hs with h | h <;> nlinarith
        · by_contra hc
          push Not at hc
          have : ((a + 2) * Y) * ((a + 2) * Y) ≤ X * X :=
            mul_self_le_mul_self (by positivity) (by linarith)
          rcases hs with h | h <;> nlinarith
        · by_contra hc
          push Not at hc
          have h1 : (a ^ 2 + 4) * Y < a * X := by linarith
          have : ((a ^ 2 + 4) * Y) * ((a ^ 2 + 4) * Y) < (a * X) * (a * X) :=
            mul_self_lt_mul_self (by positivity) h1
          rcases hs with h | h <;> nlinarith
      · simp only [hY', hX']
        refine ⟨?_, ?_, ?_⟩
        · by_contra hc
          push Not at hc
          have h1 : a * Y < X := by linarith
          have : (a * Y) * (a * Y) < X * X := mul_self_lt_mul_self (by positivity) h1
          rcases hs with h | h <;> nlinarith
        · by_contra hc
          push Not at hc
          have h1 : X ≤ (a - 2) * Y := by linarith
          have : X * X ≤ ((a - 2) * Y) * ((a - 2) * Y) := mul_self_le_mul_self hX h1
          have haY : 8 ≤ (a - 2) * (Y * Y) := by nlinarith
          rcases hs with h | h <;> nlinarith
        · by_contra hc
          push Not at hc
          have h1 : a * X < (a ^ 2 - 4) * Y := by linarith
          have : (a * X) * (a * X) < ((a ^ 2 - 4) * Y) * ((a ^ 2 - 4) * Y) :=
            mul_self_lt_mul_self (by positivity) h1
          have hA : 12 ≤ a ^ 2 - 4 := by nlinarith
          rcases hs with h | h <;> nlinarith
    obtain ⟨hY'0, hY'Y, hX'0⟩ := hineq
    have hk' : Y'.toNat < k := by omega
    have hs' : X' ^ 2 - (a ^ 2 + 4 * b) * Y' ^ 2 = 4 ∨
        X' ^ 2 - (a ^ 2 + 4 * b) * Y' ^ 2 = -4 := by
      have K := keyG hx hy
      have K' : X' ^ 2 - (a ^ 2 + 4 * b) * Y' ^ 2 =
          -b * (X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2) := by
        rw [K]; linear_combination (-(X' ^ 2 - (a ^ 2 + 4 * b) * Y' ^ 2)) * hbb
      rcases hb with rfl | ⟨rfl, _⟩ <;> rcases hs with h | h <;> rw [K', h] <;> norm_num
    obtain ⟨m, hm1, hm2⟩ := ih Y'.toNat hk' X' Y' rfl hX'0 hY'0 hs'
    obtain ⟨u1, u2⟩ := upG a b m
    refine ⟨m + 1, ?_, ?_⟩
    · rw [← hm1, ← hm2] at u1; linarith
    · rw [← hm1, ← hm2] at u2; linarith

/-- **Az általános egység-tétel:** b = 1 (minden a ≥ 1), vagy b = −1 és a ≥ 4 esetén
az X² − D·Y² = ±4 egész megoldásai előjeltől eltekintve pontosan a (V(n), U(n)) párok. -/
theorem egyseg_general (a b : ℤ) (ha : 1 ≤ a) (hb : b = 1 ∨ (b = -1 ∧ 4 ≤ a)) (X Y : ℤ) :
    (X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2 = 4 ∨ X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2 = -4) ↔
    ∃ n, |X| = Vg a b n ∧ |Y| = Ug a b n := by
  constructor
  · intro hs
    have hs' : |X| ^ 2 - (a ^ 2 + 4 * b) * |Y| ^ 2 = 4 ∨
        |X| ^ 2 - (a ^ 2 + 4 * b) * |Y| ^ 2 = -4 := by
      rw [sq_abs, sq_abs]; exact hs
    exact descentG a b ha hb _ |X| |Y| rfl (abs_nonneg X) (abs_nonneg Y) hs'
  · rintro ⟨n, hx, hy⟩
    have e : X ^ 2 - (a ^ 2 + 4 * b) * Y ^ 2 = 4 * (-b) ^ n := by
      rw [← sq_abs X, ← sq_abs Y, hx, hy, invG]
    rw [e]
    rcases hb with rfl | ⟨rfl, _⟩
    · rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
    · left; norm_num

/-- Az eddigi tétel a = b = 1 speciális esete: a Fibonacci- és a Lucas-sor. -/
theorem Ug_one_one : ∀ n : ℕ, Ug 1 1 n = fib n ∧ Vg 1 1 n = luc n
  | 0 => by simp [Ug, Vg, luc]
  | 1 => by simp [Ug, Vg, luc]
  | (n + 2) => by
    obtain ⟨h1, h2⟩ := Ug_one_one (n + 1)
    obtain ⟨h3, h4⟩ := Ug_one_one n
    have e1 : Ug 1 1 (n + 2) = 1 * Ug 1 1 (n + 1) + 1 * Ug 1 1 n := rfl
    have e2 : Vg 1 1 (n + 2) = 1 * Vg 1 1 (n + 1) + 1 * Vg 1 1 n := rfl
    rw [e1, e2, h1, h2, h3, h4, Nat.fib_add_two, luc_add_two]
    push_cast
    constructor <;> ring

/-- **A kivétel:** x² = 3x − 1 esetén (1, 1) megoldja az X² − 5Y² = −4 egyenletet,
de nem (V(n), U(n)) pár, mert V(n) ≥ 2 mindig. -/
theorem exception_three :
    (1 : ℤ) ^ 2 - ((3 : ℤ) ^ 2 + 4 * (-1)) * 1 ^ 2 = -4 ∧ ∀ n, Vg 3 (-1) n ≠ 1 := by
  have mono : ∀ n : ℕ, 2 ≤ Vg 3 (-1) n ∧ Vg 3 (-1) n ≤ Vg 3 (-1) (n + 1) := by
    intro n
    induction n with
    | zero => simp [Vg]
    | succ n ih =>
      have e : Vg 3 (-1) (n + 2) = 3 * Vg 3 (-1) (n + 1) + -1 * Vg 3 (-1) n := rfl
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, e]
      linarith [ih.1, ih.2]
  refine ⟨by norm_num, fun n h => ?_⟩
  have := (mono n).1
  omega

/-- A kivétel maga a Fibonacci-szabály két lépésben: V(n) = L(2n), U(n) = F(2n). -/
theorem exception_is_fib_squared : ∀ n : ℕ,
    Vg 3 (-1) n = luc (2 * n) ∧ Ug 3 (-1) n = fib (2 * n)
  | 0 => by simp [Ug, Vg, luc]
  | 1 => by norm_num [Ug, Vg, luc, Nat.fib_add_two]
  | (n + 2) => by
    obtain ⟨h1, h2⟩ := exception_is_fib_squared (n + 1)
    obtain ⟨h3, h4⟩ := exception_is_fib_squared n
    have eV : Vg 3 (-1) (n + 2) = 3 * Vg 3 (-1) (n + 1) + -1 * Vg 3 (-1) n := rfl
    have eU : Ug 3 (-1) (n + 2) = 3 * Ug 3 (-1) (n + 1) + -1 * Ug 3 (-1) n := rfl
    have i1 : 2 * (n + 2) = 2 * n + 2 + 2 := by ring
    have i2 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [i2] at h1 h2
    have L1 : luc (2 * n + 2 + 2) = luc (2 * n + 2) + luc (2 * n + 3) := luc_add_two _
    have L2 : luc (2 * n + 3) = luc (2 * n + 1) + luc (2 * n + 2) := luc_add_two _
    have L3 : luc (2 * n + 2) = luc (2 * n) + luc (2 * n + 1) := luc_add_two _
    have F1 : fib (2 * n + 2 + 2) = fib (2 * n + 2) + fib (2 * n + 3) := Nat.fib_add_two
    have F2 : fib (2 * n + 3) = fib (2 * n + 1) + fib (2 * n + 2) := Nat.fib_add_two
    have F3 : fib (2 * n + 2) = fib (2 * n) + fib (2 * n + 1) := Nat.fib_add_two
    rw [eV, eU, i1, h1, h2, h3, h4]
    constructor
    · have : luc (2 * n + 2 + 2) + luc (2 * n) = 3 * luc (2 * n + 2) := by omega
      have h' : ((luc (2 * n + 2 + 2) : ℕ) : ℤ) + luc (2 * n) = 3 * (luc (2 * n + 2) : ℤ) := by
        exact_mod_cast this
      linarith
    · have : fib (2 * n + 2 + 2) + fib (2 * n) = 3 * fib (2 * n + 2) := by omega
      have h' : ((fib (2 * n + 2 + 2) : ℕ) : ℤ) + fib (2 * n) = 3 * (fib (2 * n + 2) : ℤ) := by
        exact_mod_cast this
      linarith

/-! ## X. A 2. tétel: az egyetlen nyitott szabály

A minimális szabályok x(n+1) = a·x(n) + b·x(n−1), a, b ∈ {−1, 0, 1}, x(0) = 0,
x(1) = 1.  Ez pontosan az `Ug a b` sor.  A kilencből hét korlátos, kettő nem,
és az a kettő ugyanaz a sor ellentétes irányban olvasva. -/

/-- Ha a szomszédos párok egy véges, a lépésre zárt listán maradnak, a sor korlátos. -/
theorem bounded_of_cycle (a b : ℤ) (S : List (ℤ × ℤ)) (h0 : ((0 : ℤ), (1 : ℤ)) ∈ S)
    (hstep : ∀ p ∈ S, (p.2, a * p.2 + b * p.1) ∈ S) (hbd : ∀ p ∈ S, |p.1| ≤ 1) :
    ∀ n, |Ug a b n| ≤ 1 := by
  have key : ∀ n, (Ug a b n, Ug a b (n + 1)) ∈ S := by
    intro n
    induction n with
    | zero => simpa [Ug] using h0
    | succ n ih =>
      have h := hstep _ ih
      have e : Ug a b (n + 1 + 1) = a * Ug a b (n + 1) + b * Ug a b n := rfl
      rw [e]
      exact h
  intro n
  exact hbd _ (key n)

/-- A Fibonacci-sor nem korlátos. -/
theorem fib_unbounded (M : ℤ) : ∃ n, M < (fib n : ℤ) := by
  refine ⟨M.toNat + 2, ?_⟩
  have h := Nat.le_fib_add_one (M.toNat + 2)
  have h' : ((M.toNat + 2 : ℕ) : ℤ) ≤ (fib (M.toNat + 2) : ℤ) + 1 := by exact_mod_cast h
  have h2 : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  push_cast at h'
  linarith

/-- A visszafelé olvasott szabály: x(n) = (−1)ⁿ⁺¹·F(n) = F(−n). -/
theorem Ug_neg_one_one : ∀ n : ℕ, Ug (-1) 1 n = (-1) ^ (n + 1) * (fib n : ℤ)
  | 0 => by simp [Ug]
  | 1 => by simp [Ug]
  | (n + 2) => by
    have h1 := Ug_neg_one_one (n + 1)
    have h0 := Ug_neg_one_one n
    have e : Ug (-1) 1 (n + 2) = -1 * Ug (-1) 1 (n + 1) + 1 * Ug (-1) 1 n := rfl
    have f : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by exact_mod_cast Nat.fib_add_two
    rw [e, h1, h0, f]
    ring

/-- **A két nyitott szabály ugyanaz a sor:** előre F(n), visszafelé F(−n). -/
theorem ket_nyitott_ugyanaz (n : ℕ) : Ug 1 1 n = Int.fib n ∧ Ug (-1) 1 n = Int.fib (-n) := by
  refine ⟨?_, ?_⟩
  · rw [Int.fib_natCast, (Ug_one_one n).1]
  · rw [Int.fib_neg_natCast, Ug_neg_one_one]

theorem abs_Ug_open (n : ℕ) : |Ug 1 1 n| = fib n ∧ |Ug (-1) 1 n| = fib n := by
  refine ⟨?_, ?_⟩
  · rw [(Ug_one_one n).1, Nat.abs_cast]
  · rw [Ug_neg_one_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]

/-- **2. tétel (az egyetlen nyitott szabály).**  A kilenc minimális szabály közül
pontosan az (a, b) = (1, 1) és a (−1, 1) ad nem korlátos sort. -/
theorem egyetlen_nyitott_szabaly (a b : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    (∃ M : ℤ, ∀ n, |Ug a b n| ≤ M) ↔ ¬((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = 1)) := by
  have unb : ∀ c : ℤ, c = 1 ∨ c = -1 → ¬ ∃ M : ℤ, ∀ n, |Ug c 1 n| ≤ M := by
    rintro c hc ⟨M, hM⟩
    obtain ⟨n, hn⟩ := fib_unbounded M
    have := hM n
    rcases hc with rfl | rfl
    · rw [(abs_Ug_open n).1] at this; linarith
    · rw [(abs_Ug_open n).2] at this; linarith
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · -- (−1, −1): 3-as periódus
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, -1), (-1, 0)] (by decide) (by decide) (by decide)⟩⟩
  · -- (−1, 0): váltakozik
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, -1), (-1, 1)] (by decide) (by decide) (by decide)⟩⟩
  · -- (−1, 1): nő, a Fibonacci-sor visszafelé
    exact ⟨fun h => absurd h (unb (-1) (Or.inr rfl)), fun h => absurd (Or.inr ⟨rfl, rfl⟩) h⟩
  · -- (0, −1): 4-es periódus
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, 0), (0, -1), (-1, 0)] (by decide) (by decide) (by decide)⟩⟩
  · -- (0, 0): kialszik
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, 0), (0, 0)] (by decide) (by decide) (by decide)⟩⟩
  · -- (0, 1): 2-es periódus
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, 0)] (by decide) (by decide) (by decide)⟩⟩
  · -- (1, −1): 6-os periódus
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0)] (by decide) (by decide)
      (by decide)⟩⟩
  · -- (1, 0): állandó
    exact ⟨fun _ => by norm_num, fun _ => ⟨1, bounded_of_cycle _ _
      [(0, 1), (1, 1)] (by decide) (by decide) (by decide)⟩⟩
  · -- (1, 1): nő, a Fibonacci-sor
    exact ⟨fun h => absurd h (unb 1 (Or.inl rfl)), fun h => absurd (Or.inl ⟨rfl, rfl⟩) h⟩

/-! ## XI. A 14. tétel: a Lucas-számok kimaradó számok -/

/-- Kimaradó szám: sem Fibonacci-szám, sem egy Fibonacci-szám kétszerese. -/
def Kimarado (v : ℕ) : Prop := (∀ m, fib m ≠ v) ∧ (∀ m, 2 * fib m ≠ v)

/-- **14. tétel.** Minden n ≥ 4-re L(n) kimaradó szám. -/
theorem luc_kimarado (j : ℕ) : Kimarado (luc (j + 4)) := by
  have hL : luc (j + 4) = fib (j + 5) + fib (j + 3) := luc_succ_eq (j + 3)
  have e4 : fib (j + 4) = fib (j + 2) + fib (j + 3) := Nat.fib_add_two
  have e5 : fib (j + 5) = fib (j + 3) + fib (j + 4) := Nat.fib_add_two
  have e6 : fib (j + 6) = fib (j + 4) + fib (j + 5) := Nat.fib_add_two
  have p3 : 0 < fib (j + 3) := Nat.fib_pos.mpr (by omega)
  have p2 : 0 < fib (j + 2) := Nat.fib_pos.mpr (by omega)
  have l23 : fib (j + 2) < fib (j + 3) := Nat.fib_lt_fib_succ (by omega)
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rcases Nat.lt_or_ge m (j + 6) with h | h
    · have := Nat.fib_mono (show m ≤ j + 5 by omega)
      omega
    · have := Nat.fib_mono h
      omega
  · rcases Nat.lt_or_ge m (j + 5) with h | h
    · have := Nat.fib_mono (show m ≤ j + 4 by omega)
      omega
    · have := Nat.fib_mono h
      omega

/-- A korlát éles: L(0), L(1), L(2) Fibonacci-szám, L(3) = 2·F(3). -/
theorem luc_small_not_kimarado :
    luc 0 = fib 3 ∧ luc 1 = fib 1 ∧ luc 2 = fib 4 ∧ luc 3 = 2 * fib 3 := by decide

/-! ## XII. A 11–13. tétel határértékei: a sugarak

A 12. tétel: ha φ^(i+1) < k < φ^(i+2), akkor k·F(n) elég nagy n-re az
[F(n+i+1), F(n+i+2)) fordulaton áll, és a szöge 360°·(k − φ^(i+1))/φ^i-hez tart. -/

/-- F(n+i)/F(n) → φⁱ. -/
theorem tendsto_fib_add_div (i : ℕ) :
    Filter.Tendsto (fun n : ℕ => (fib (n + i) : ℝ) / fib n) Filter.atTop
      (nhds (goldenRatio ^ i)) := by
  induction i with
  | zero =>
    have h : (fun n : ℕ => (fib (n + 0) : ℝ) / fib n) =ᶠ[Filter.atTop] fun _ => (1 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hf : (fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
      simp [hf]
    rw [pow_zero]
    exact (Filter.tendsto_congr' h).mpr tendsto_const_nhds
  | succ i ih =>
    have hr : Filter.Tendsto (fun n : ℕ => (fib (n + i + 1) : ℝ) / fib (n + i))
        Filter.atTop (nhds goldenRatio) :=
      tendsto_fib_succ_div_fib_atTop.comp (Filter.tendsto_add_atTop_nat i)
    have hp := hr.mul ih
    rw [pow_succ, mul_comm]
    refine (Filter.tendsto_congr' ?_).mp hp
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (fib (n + i) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
    rw [show n + (i + 1) = n + i + 1 by ring]
    field_simp

/-- **12. tétel (a szorzók sugarai).** -/
theorem multiplier_ray (k i : ℕ) (h1 : goldenRatio ^ (i + 1) < k)
    (h2 : (k : ℝ) < goldenRatio ^ (i + 2)) :
    (∀ᶠ n in Filter.atTop, OnTurn (k * fib n) (n + i + 1)) ∧
    Filter.Tendsto (fun n => theta (k * fib n) (n + i + 1)) Filter.atTop
      (nhds (360 * ((k : ℝ) - goldenRatio ^ (i + 1)) / goldenRatio ^ i)) := by
  have r1 := tendsto_fib_add_div (i + 1)
  have r2 := tendsto_fib_add_div (i + 2)
  have r0 := tendsto_fib_add_div i
  have ev1 := r1.eventually_lt_const h1
  have ev2 := r2.eventually_const_lt h2
  refine ⟨?_, ?_⟩
  · filter_upwards [ev1, ev2, Filter.eventually_ge_atTop 1] with n hn1 hn2 hn
    have hf : (0 : ℝ) < fib n := by exact_mod_cast Nat.fib_pos.mpr hn
    rw [div_lt_iff₀ hf] at hn1
    rw [lt_div_iff₀ hf] at hn2
    unfold OnTurn
    have a1 : fib (n + (i + 1)) < k * fib n := by exact_mod_cast hn1
    have a2 : k * fib n < fib (n + (i + 2)) := by exact_mod_cast hn2
    rw [show n + i + 1 + 1 = n + (i + 2) by ring, show n + i + 1 = n + (i + 1) by ring]
    exact ⟨a1.le, a2⟩
  · have hφ : goldenRatio ^ i ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
    have lim := ((tendsto_const_nhds (x := (k : ℝ))).sub r1).div r0 hφ
    have lim' := lim.const_mul 360
    rw [show 360 * (((k : ℝ) - goldenRatio ^ (i + 1)) / goldenRatio ^ i) =
      360 * ((k : ℝ) - goldenRatio ^ (i + 1)) / goldenRatio ^ i by ring] at lim'
    refine (Filter.tendsto_congr' ?_).mp lim'
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hf : (fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
    unfold theta
    rw [show n + i + 1 - 1 = n + i by omega, show n + i + 1 = n + (i + 1) by ring]
    push_cast
    simp only [Pi.div_apply]
    field_simp

/-- **11. tétel (az aranyszög-gerinc), határérték:** θ(2F(n)) → 360°·(2 − φ) = 360°/φ². -/
theorem spine_limit :
    Filter.Tendsto (fun n => theta (2 * fib n) (n + 1)) Filter.atTop
      (nhds (360 * (2 - goldenRatio))) := by
  have h1 : goldenRatio ^ (0 + 1) < ((2 : ℕ) : ℝ) := by
    norm_num; exact goldenRatio_lt_two
  have h2 : ((2 : ℕ) : ℝ) < goldenRatio ^ (0 + 2) := by
    norm_num; nlinarith [one_lt_goldenRatio, goldenRatio_sq]
  have := (multiplier_ray 2 0 h1 h2).2
  simpa using this

theorem two_sub_gold : 2 - goldenRatio = 1 / goldenRatio ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 goldenRatio_ne_zero)]
  linear_combination (1 - goldenRatio) * goldenRatio_sq

/-- **13. tétel, határérték:** θ(L(n)) → 360°·(φ − 1) = 360°/φ. -/
theorem lucas_limit :
    Filter.Tendsto (fun k => theta (luc (k + 1)) (k + 2)) Filter.atTop
      (nhds (360 * (goldenRatio - 1))) := by
  have hs := spine_limit.comp (Filter.tendsto_add_atTop_nat 1)
  have h := hs.const_sub 360
  rw [show (360 : ℝ) - 360 * (2 - goldenRatio) = 360 * (goldenRatio - 1) by ring] at h
  refine (Filter.tendsto_congr' ?_).mp h
  filter_upwards with k
  have m := mirror_360 k
  simp only [Function.comp]
  linarith

/-! ## XIII. A 8. állítás: az összeadás előjelet vált, a kivonás megőriz -/

/-- Q₊(x, y) = x² − xy − y² és Q₋(x, y) = x² − xy + y². -/
def Qplus (x y : ℤ) : ℤ := x ^ 2 - x * y - y ^ 2
def Qminus (x y : ℤ) : ℤ := x ^ 2 - x * y + y ^ 2

/-- **8. állítás.** Az összeadó lépés Q₊ előjelét váltja, a kivonó lépés Q₋-t megőrzi. -/
theorem osszeadas_kivonas (x y : ℤ) :
    Qplus (x + y) x = -Qplus x y ∧ Qminus (x - y) x = Qminus x y := by
  unfold Qplus Qminus
  constructor <;> ring

/-! ## XIV. Az idő-tengely: a kimaradó számok megszámlálása (E tétel, A4)

H(v) a v-ig (v-t is beleértve) terjedő kimaradó számok száma: ennyivel emelkedik a
spirál.  A tételek: minden m ≥ 4 fordulaton pontosan F(m−1) − 2 kimaradó szám van;
H(F(m+1)) = F(m+1) − 2m + 3; és zárt alakban, ha v az m-edik fordulaton áll,
H(v) = v − 2m + 5 − [v ≥ 2F(m−1)]. -/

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

/-- **A kimaradó számok zárt alakja (A4).** Ha v az m = t+4-edik fordulaton áll:
H(v) = v − 2m + 5 − [v ≥ 2F(m−1)]. -/
theorem Hc_closed (t v : ℕ) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5)) :
    Hc v + 2 * (t + 4) + (if 2 * fib (t + 3) ≤ v then 1 else 0) = v + 5 := by
  unfold Hc
  have hk := Kc_add (fib (t + 4)) (v + 1) (by omega)
  have hb := Kc_fib t
  have hc := turn_count t v h1 h2
  split_ifs at hc ⊢ <;> omega

/-- **Az idő-tengely (E tétel):** H(F(m+1)) = F(m+1) − 2m + 3 (m = t + 4). -/
theorem time_axis (t : ℕ) : Hc (fib (t + 5)) + 2 * (t + 4) = fib (t + 5) + 3 := by
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have e6 : fib (t + 6) = fib (t + 4) + fib (t + 5) := Nat.fib_add_two
  have l34 : fib (t + 3) < fib (t + 4) := Nat.fib_lt_fib_succ (by omega)
  have p4 : 0 < fib (t + 4) := Nat.fib_pos.mpr (by omega)
  have h : Hc (fib (t + 5)) + 2 * (t + 1 + 4) +
      (if 2 * fib (t + 4) ≤ fib (t + 5) then 1 else 0) = fib (t + 5) + 5 :=
    Hc_closed (t + 1) (fib (t + 5)) le_rfl (show fib (t + 5) < fib (t + 6) by omega)
  split_ifs at h <;> omega

end Kimaradok

end Egyseg

/-! ## VII. Mire támaszkodik a bizonyítás -/

#print axioms Egyseg.egyseg_Z
#print axioms Egyseg.ketirany_Z
#print axioms Egyseg.side_eq_invariant
#print axioms Egyseg.mirror_360
#print axioms Egyseg.magnified
#print axioms Egyseg.egyseg_general
#print axioms Egyseg.exception_three
#print axioms Egyseg.exception_is_fib_squared
#print axioms Egyseg.egyetlen_nyitott_szabaly
#print axioms Egyseg.luc_kimarado
#print axioms Egyseg.multiplier_ray
#print axioms Egyseg.lucas_limit
#print axioms Egyseg.Hc_closed
#print axioms Egyseg.time_axis
#print axioms Egyseg.turn_lift
