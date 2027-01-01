/-
Mit számol az egész térfogat? A tóruszon az aranylépés kettesével visszatérő pontjait.
A diagram, a tágulás kérdése és az egész térfogat iránya: Molnár Gábor. Az egész térfogat W(n) = L(2n) − 2: Dotti.
A visszatérő pontok olvasata és a kézi bizonyítás: Astra (ChatGPT, OpenAI), 2026. december 27.
A formalizálás: Opus (Claude, Anthropic), 2026. december 27.

Hogy egy egész mátrix fixpontjainak száma determináns, ismert tétel (pl. Baake, Roberts, Weiss 2008);
itt magából a körből bizonyítjuk. Nem állítjuk, hogy a tér tórusz.
-/
import Spek.EgeszTerfogat
import Spek.Metszes

namespace TerfogatPontok

open Real
set_option autoImplicit false

/-- A tórusz: két kör szorzata, ℝ²/ℤ². -/
abbrev T2 := UnitAddCircle × UnitAddCircle

/-! ### 1. Pontok a körön -/

lemma kor_nat {n : ℕ} (hn : 0 < n) : Nat.card {u : UnitAddCircle // n • u = 0} = n := by
  have b : Function.Bijective (fun m : Fin n =>
      (⟨(((m : ℕ) : ℝ) / n * 1 : ℝ), (AddCircle.nsmul_eq_zero_iff hn).2 ⟨m, m.2, rfl⟩⟩ :
        {u : UnitAddCircle // n • u = 0})) := by
    refine ⟨fun m₁ m₂ h => Fin.ext ?_, fun u => ?_⟩
    · have h := Subtype.mk.inj h
      simp_rw [AddCircle.natCast_div_mul_eq_nsmul] at h
      refine nsmul_injOn_Iio_addOrderOf ?_ ?_ h <;> rw [AddCircle.addOrderOf_period_div hn]
      exacts [m₁.2, m₂.2]
    · obtain ⟨m, hm, e⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 u.2
      exact ⟨⟨m, hm⟩, Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A d•u = c egyenletnek |d| megoldása van a körön. -/
lemma kor {d : ℤ} (hd : d ≠ 0) (c : UnitAddCircle) :
    Nat.card {u : UnitAddCircle // d • u = c} = d.natAbs := by
  obtain ⟨x, hx⟩ := IsDivisibleBy.surjective_smul UnitAddCircle ℤ hd c
  have hx : d • x = c := hx
  rw [← kor_nat (Int.natAbs_pos.2 hd)]
  refine Nat.card_congr ((Equiv.subRight x).subtypeEquiv fun u => ?_)
  show d • u = c ↔ d.natAbs • (u - x) = 0
  have e : d.natAbs • (u - x) = 0 ↔ d • (u - x) = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq d with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [neg_smul, neg_eq_zero]
  rw [e, smul_sub, hx, sub_eq_zero]

/-! ### 2. Pontok a tóruszon: a darabszám a determináns -/

lemma haromszog {a d : ℤ} (b : ℤ) (ha : a ≠ 0) (hd : d ≠ 0) :
    Nat.card {v : T2 // a • v.1 + b • v.2 = 0 ∧ d • v.2 = 0} = a.natAbs * d.natAbs := by
  have fy : Finite {y : UnitAddCircle // d • y = 0} :=
    Nat.finite_of_card_ne_zero (by rw [kor hd]; exact Int.natAbs_ne_zero.2 hd)
  have fx : ∀ y : {y : UnitAddCircle // d • y = 0}, Finite {x : UnitAddCircle // a • x = -(b • y.1)} := fun y =>
    Nat.finite_of_card_ne_zero (by rw [kor ha]; exact Int.natAbs_ne_zero.2 ha)
  have : Fintype {y : UnitAddCircle // d • y = 0} := Fintype.ofFinite _
  let e : {v : T2 // a • v.1 + b • v.2 = 0 ∧ d • v.2 = 0} ≃
      Σ y : {y : UnitAddCircle // d • y = 0}, {x : UnitAddCircle // a • x = -(b • y.1)} :=
    { toFun := fun v => ⟨⟨v.1.2, v.2.2⟩, ⟨v.1.1, eq_neg_of_add_eq_zero_left v.2.1⟩⟩
      invFun := fun s => ⟨(s.2.1, s.1.1), by rw [s.2.2]; exact neg_add_cancel _, s.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun y _ => kor ha _, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, kor hd, smul_eq_mul, mul_comm]

/-- **A darabszám a determináns:** ha ps − qr ≠ 0, a px + qy = 0, rx + sy = 0 rendszernek a tóruszon
pontosan |ps − qr| megoldása van. -/
theorem pontok {p q r s : ℤ} (h : p * s - q * r ≠ 0) :
    Nat.card {v : T2 // p • v.1 + q • v.2 = 0 ∧ r • v.1 + s • v.2 = 0} = (p * s - q * r).natAbs := by
  have hg : (Int.gcd p r : ℤ) ≠ 0 := by
    intro c
    have c := Int.gcd_eq_zero_iff.1 (Int.natCast_eq_zero.1 c)
    exact h (by rw [c.1, c.2]; ring)
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left p r
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right p r
  have B := Int.gcd_eq_gcd_ab p r
  set g : ℤ := (Int.gcd p r : ℤ)
  set m := Int.gcdA p r
  set n := Int.gcdB p r
  have u : p' * m + r' * n = 1 := by
    apply mul_left_cancel₀ hg
    linear_combination -B - m * hp - n * hr
  have D : p * s - q * r = g * (p' * s - r' * q) := by linear_combination s * hp - q * hr
  have hd : p' * s - r' * q ≠ 0 := fun c => h (by rw [D, c, mul_zero])
  rw [D, Int.natAbs_mul, ← haromszog (m * q + n * s) hg hd]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  obtain ⟨x, y⟩ := v
  have e1 : g • x + (m * q + n * s) • y = m • (p • x + q • y) + n • (r • x + s • y) := by
    match_scalars
    · linear_combination B
    · ring
  have e2 : (p' * s - r' * q) • y = p' • (r • x + s • y) - r' • (p • x + q • y) := by
    match_scalars
    · ring
    · linear_combination r' * hp - p' * hr
  have e3 : p • x + q • y = p' • (g • x + (m * q + n * s) • y) - n • ((p' * s - r' * q) • y) := by
    match_scalars
    · linear_combination hp
    · linear_combination -q * u
  have e4 : r • x + s • y = r' • (g • x + (m * q + n * s) • y) + m • ((p' * s - r' * q) • y) := by
    match_scalars
    · linear_combination hr
    · linear_combination -s * u
  show p • x + q • y = 0 ∧ r • x + s • y = 0 ↔ g • x + (m * q + n * s) • y = 0 ∧ (p' * s - r' * q) • y = 0
  constructor
  · rintro ⟨h1, h2⟩; rw [e1, e2, h1, h2]; simp
  · rintro ⟨h1, h2⟩; rw [e3, e4, h1, h2]; simp

/-! ### 3. A lépés a tóruszon -/

/-- A fémes szabály lépése a tóruszon: (x, y) ↦ (a·x + y, x). -/
def lep (a : ℤ) (v : T2) : T2 := (a • v.1 + v.2, v.1)

local notation "U" => Metszes.U

lemma U_rec (a : ℤ) (n : ℕ) : U a (n + 2) = a * U a (n + 1) + U a n := rfl

lemma lep_iter (a : ℤ) (v : T2) : ∀ n, (lep a)^[n + 1] v =
    (U a (n + 2) • v.1 + U a (n + 1) • v.2, U a (n + 1) • v.1 + U a n • v.2)
  | 0 => by
    show (a • v.1 + v.2, v.1) = _
    simp [Metszes.U]
  | n + 1 => by
    rw [Function.iterate_succ_apply', lep_iter a v n]
    refine Prod.ext ?_ rfl
    show a • (U a (n + 2) • v.1 + U a (n + 1) • v.2) + (U a (n + 1) • v.1 + U a n • v.2) =
      U a (n + 3) • v.1 + U a (n + 2) • v.2
    rw [U_rec a (n + 1), U_rec a n]
    match_scalars <;> ring

lemma cassini (a : ℤ) : ∀ n, U a (n + 2) * U a n - U a (n + 1) ^ 2 = (-1) ^ (n + 1)
  | 0 => by simp [Metszes.U]
  | n + 1 => by
    have := cassini a n
    have e := U_rec a (n + 1)
    have e' := U_rec a n
    rw [e, pow_succ (-1 : ℤ) (n + 1)]
    linear_combination -this - U a (n + 2) * e'

lemma U_poz {a : ℤ} (ha : 1 ≤ a) : ∀ n, 0 ≤ U a n ∧ 1 ≤ U a (n + 1)
  | 0 => by simp [Metszes.U]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := U_poz ha n
    refine ⟨by omega, ?_⟩
    rw [U_rec]; nlinarith

/-- A nyom: a kísérő (Lucas-típusú) sor, V(n) = U(n+1) + U(n−1). -/
def V (a : ℤ) (n : ℕ) : ℤ := U a (n + 1) + U a (n - 1)

lemma V_nagy {a : ℤ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) : 3 ≤ V a (2 * n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  show 3 ≤ U a (2 * n + 3) + U a (2 * n + 1)
  have h1 := (U_poz ha (2 * n)).2
  have h2 := (U_poz ha (2 * n + 1)).2
  rw [U_rec a (2 * n + 1)]; nlinarith

/-- **Az egész fémes családra:** 2n lépés után pontosan V(2n) − 2 pont tér vissza a helyére. -/
theorem visszater_femes {a : ℤ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {v : T2 // (lep a)^[2 * n] v = v} : ℤ) = V a (2 * n) - 2 := by
  have hV := V_nagy ha hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hV' : 3 ≤ U a (2 * n + 3) + U a (2 * n + 1) := hV
  have c := cassini a (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow] at c
  have D : (U a (2 * n + 3) - 1) * (U a (2 * n + 1) - 1) - U a (2 * n + 2) * U a (2 * n + 2) =
      -(U a (2 * n + 3) + U a (2 * n + 1) - 2) := by
    have c' : U a (2 * n + 3) * U a (2 * n + 1) - U a (2 * n + 2) ^ 2 = 1 := c
    linear_combination c'
  have key := pontok (p := U a (2 * n + 3) - 1) (q := U a (2 * n + 2)) (r := U a (2 * n + 2))
    (s := U a (2 * n + 1) - 1) (by rw [D]; omega)
  have e : Nat.card {v : T2 // (lep a)^[2 * (n + 1)] v = v} = Nat.card {v : T2 //
      (U a (2 * n + 3) - 1) • v.1 + U a (2 * n + 2) • v.2 = 0 ∧
      U a (2 * n + 2) • v.1 + (U a (2 * n + 1) - 1) • v.2 = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, lep_iter, Prod.ext_iff]
    show U a (2 * n + 3) • v.1 + U a (2 * n + 2) • v.2 = v.1 ∧
      U a (2 * n + 2) • v.1 + U a (2 * n + 1) • v.2 = v.2 ↔ _
    rw [← sub_eq_zero (b := v.1), ← sub_eq_zero (b := v.2)]
    refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_) <;> module
  rw [e, key, D]
  show _ = U a (2 * n + 3) + U a (2 * n + 1) - 2
  omega

/-- **És pontosan V(2n) + 2 pont jut az ellentettjébe.** -/
theorem ellentett_femes {a : ℤ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {v : T2 // (lep a)^[2 * n] v = -v} : ℤ) = V a (2 * n) + 2 := by
  have hV := V_nagy ha hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hV' : 3 ≤ U a (2 * n + 3) + U a (2 * n + 1) := hV
  have c := cassini a (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow] at c
  have D : (U a (2 * n + 3) + 1) * (U a (2 * n + 1) + 1) - U a (2 * n + 2) * U a (2 * n + 2) =
      U a (2 * n + 3) + U a (2 * n + 1) + 2 := by
    have c' : U a (2 * n + 3) * U a (2 * n + 1) - U a (2 * n + 2) ^ 2 = 1 := c
    linear_combination c'
  have key := pontok (p := U a (2 * n + 3) + 1) (q := U a (2 * n + 2)) (r := U a (2 * n + 2))
    (s := U a (2 * n + 1) + 1) (by rw [D]; omega)
  have e : Nat.card {v : T2 // (lep a)^[2 * (n + 1)] v = -v} = Nat.card {v : T2 //
      (U a (2 * n + 3) + 1) • v.1 + U a (2 * n + 2) • v.2 = 0 ∧
      U a (2 * n + 2) • v.1 + (U a (2 * n + 1) + 1) • v.2 = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, lep_iter, Prod.ext_iff]
    show U a (2 * n + 3) • v.1 + U a (2 * n + 2) • v.2 = -v.1 ∧
      U a (2 * n + 2) • v.1 + U a (2 * n + 1) • v.2 = -v.2 ↔ _
    rw [← sub_eq_zero (b := -v.1), ← sub_eq_zero (b := -v.2)]
    refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_) <;> module
  rw [e, key, D]
  show _ = U a (2 * n + 3) + U a (2 * n + 1) + 2
  omega

/-! ### 4. A Fibonacci-lépés: a térfogat a visszatérő pontok száma -/

lemma V_luc : ∀ n, V 1 (n + 1) = Egyseg.luc (n + 1) ∧ V 1 (n + 2) = Egyseg.luc (n + 2)
  | 0 => by decide
  | n + 1 => by
    obtain ⟨h1, h2⟩ := V_luc n
    refine ⟨h2, ?_⟩
    have e : V 1 (n + 3) = V 1 (n + 2) + V 1 (n + 1) := by
      show U 1 (n + 4) + U 1 (n + 2) = U 1 (n + 3) + U 1 (n + 1) + (U 1 (n + 2) + U 1 n)
      rw [U_rec 1 (n + 2), U_rec 1 n]; ring
    rw [show n + 1 + 2 = n + 3 by ring, e, h1, h2, show Egyseg.luc (n + 3) = Egyseg.luc (n + 1) + Egyseg.luc (n + 2) from rfl]
    push_cast; ring

lemma V_w {n : ℕ} (hn : 1 ≤ n) : V 1 (2 * n) = EgeszTerfogat.w n + 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold EgeszTerfogat.w
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, (V_luc (2 * n)).2]; ring

/-- **A térfogat a visszatérő pontok száma:** 1, 5, 16, 45, 121, … -/
theorem visszater {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {v : T2 // (lep 1)^[2 * n] v = v} : ℤ) = EgeszTerfogat.w n := by
  rw [visszater_femes le_rfl hn, V_w hn]; ring

/-- **Az ellentettjükbe jutók mindig pontosan néggyel többen vannak.** -/
theorem ellentett {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {v : T2 // (lep 1)^[2 * n] v = -v} : ℤ) = EgeszTerfogat.w n + 4 := by
  rw [ellentett_femes le_rfl hn, V_w hn]; ring

/-- **A két darabszám aránya a fényóra és a tágulás közös képlete:** tanh²(n·ln φ). -/
theorem arany {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {v : T2 // (lep 1)^[2 * n] v = v} : ℝ) / Nat.card {v : T2 // (lep 1)^[2 * n] v = -v} =
      tanh (n * log goldenRatio) ^ 2 := by
  have h1 : (Nat.card {v : T2 // (lep 1)^[2 * n] v = v} : ℝ) = EgeszTerfogat.w n := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (visszater hn)
  have h2 : (Nat.card {v : T2 // (lep 1)^[2 * n] v = -v} : ℝ) = EgeszTerfogat.w n + 4 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (ellentett hn)
  have c := cosh_sq (n * log goldenRatio)
  have p := cosh_pos (n * log goldenRatio)
  rw [h1, h2, EgeszTerfogat.w_sinh, tanh_eq_sinh_div_cosh, div_pow, c]
  have : (sinh (n * log goldenRatio) ^ 2 + 1) ≠ 0 := by positivity
  field_simp

/-- **Az első lépés:** egy pont tér vissza, öt jut az ellentettjébe; ez az egyötöd. -/
theorem elso_lepes : Nat.card {v : T2 // (lep 1)^[2] v = v} = 1 ∧ Nat.card {v : T2 // (lep 1)^[2] v = -v} = 5 := by
  have h1 := visszater (n := 1) le_rfl
  have h2 := ellentett (n := 1) le_rfl
  rw [show EgeszTerfogat.w 1 = 1 by decide] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **A kétszer annyi lépés darabszáma a két darabszám szorzata.** -/
theorem szorzat {n : ℕ} (hn : 1 ≤ n) : Nat.card {v : T2 // (lep 1)^[2 * (2 * n)] v = v} =
    Nat.card {v : T2 // (lep 1)^[2 * n] v = v} * Nat.card {v : T2 // (lep 1)^[2 * n] v = -v} := by
  have k : EgeszTerfogat.w (2 * n) = EgeszTerfogat.w n * (EgeszTerfogat.w n + 4) := by
    have : (EgeszTerfogat.w (2 * n) : ℝ) = EgeszTerfogat.w n * (EgeszTerfogat.w n + 4) := by
      rw [EgeszTerfogat.w_sinh, EgeszTerfogat.w_sinh]
      push_cast
      rw [show 2 * (n : ℝ) * log goldenRatio = 2 * (n * log goldenRatio) by ring, sinh_two_mul]
      linear_combination 16 * sinh (n * log goldenRatio) ^ 2 * cosh_sq (n * log goldenRatio)
    exact_mod_cast this
  have : (Nat.card {v : T2 // (lep 1)^[2 * (2 * n)] v = v} : ℤ) =
      Nat.card {v : T2 // (lep 1)^[2 * n] v = v} * Nat.card {v : T2 // (lep 1)^[2 * n] v = -v} := by
    rw [visszater (by omega : 1 ≤ 2 * n), visszater hn, ellentett hn, k]
  exact_mod_cast this

/-- **A fémes család:** két lépés után a² pont tér vissza, a² + 4 jut az ellentettjébe; egyetlen visszatérő
pont pontosan a Fibonacci-szabálynál van. -/
theorem femes {a : ℤ} (ha : 1 ≤ a) :
    (Nat.card {v : T2 // (lep a)^[2] v = v} : ℤ) = a ^ 2 ∧
    (Nat.card {v : T2 // (lep a)^[2] v = -v} : ℤ) = a ^ 2 + 4 ∧
    (Nat.card {v : T2 // (lep a)^[2] v = v} = 1 ↔ a = 1) := by
  have v : V a (2 * 1) = a ^ 2 + 2 := by
    show a * (a * 1 + 0) + 1 + 1 = _; ring
  have h1 := visszater_femes ha (n := 1) le_rfl
  have h2 := ellentett_femes ha (n := 1) le_rfl
  rw [v] at h1 h2
  have h1' : (Nat.card {v : T2 // (lep a)^[2] v = v} : ℤ) = a ^ 2 := by rw [h1]; ring
  refine ⟨h1', by rw [h2]; ring, fun h => ?_, fun h => ?_⟩
  · rw [h] at h1'; push_cast at h1'; nlinarith
  · rw [h] at h1' ⊢; exact_mod_cast h1'

end TerfogatPontok

#print axioms TerfogatPontok.pontok
#print axioms TerfogatPontok.visszater_femes
#print axioms TerfogatPontok.ellentett_femes
#print axioms TerfogatPontok.visszater
#print axioms TerfogatPontok.ellentett
#print axioms TerfogatPontok.arany
#print axioms TerfogatPontok.elso_lepes
#print axioms TerfogatPontok.szorzat
#print axioms TerfogatPontok.femes
