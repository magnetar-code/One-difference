/-
  KettosviszonyMinimalpolinom.lean
  Az „Egyetlen szám” tétel utolsó, eddig nem formalizált része: a minimálpolinomos tétel,
  és vele a teljes tétel minden egész szabályra.

  K = (1 - t^(x+y)) (1 - t^(y+z)) / ((1 - t^(x+y+z)) (1 - t^y)), t = β/α.
  Ha t egy B·t² + E·t + B = 0 egyenlet valós gyöke (B, E egész, B ≠ 0) és |t| < 1
  (ilyen minden x² = a·x + b egész szabály t-je: B = b, E = a² + 2b), akkor
  K egyetlen értéke megadja y-t és az {x, z} párt.

  A bizonyítás menete:
  1. Az ütközési polinom (1 - X)^4-szerese, D = Π(1 - X^n) - Π(1 - X^n), legalsó nem nulla
     együtthatója ±1, vagy ±2 (ez utóbbi csak akkor, ha y = y′ és a kisebb oldalon x = z)
     (2. és 3. lemma; ChatGPT racionális t-re, Opus_R7 általánosította).
  2. Gauss-lemma: t primitív egész minimálpolinomjának konstans tagja osztja ezt az együtthatót.
     Racionális t-nél (1/t-re alkalmazva) ebből t = ±1/2; irracionális t-nél a minimálpolinom
     d·t² + e·t + d, és |d| ≤ 2.
  3. A maradék esetek: |d| ≤ 2 esetén e² ≥ 9d², vagyis t az ablakban van (KettosviszonyAblak);
     t = -1/2: KettosviszonyMinuszFel; t = 1/2: a −2-es eset pozitív t-nél monotonitás miatt
     lehetetlen.

  Fordítás: lakefile.toml-ban [[lean_lib]] name = "Ablak" és [[lean_lib]] name = "MinuszFel"
  (a KettosviszonyAblak.lean, ill. a KettosviszonyMinuszFel.lean Ablak.lean, ill. MinuszFel.lean
  néven), `lake build MinuszFel`, utána `lake env lean KettosviszonyMinimalpolinom.lean`.
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma (propext, Classical.choice, Quot.sound).

  Formalizálás: Opus (Claude Opus 5.5), Opus_R9, 2026-12-14. Molnár Gábor:
  „Egy különbség, két irány, egy invariáns”.
-/
import Spek.KettosviszonyMinuszFel

open Polynomial

namespace KettosviszonyAblak

/-! ## 1. Az ütközési polinom és a legalsó együttható -/

/-- Négy (1 - X^n) tényező szorzata. -/
noncomputable def Pi4 (a b c d : ℕ) : ℤ[X] :=
  (1 - X ^ a) * (1 - X ^ b) * (1 - X ^ c) * (1 - X ^ d)

/-- Az ütközési polinom (1 - X)^4-szerese: K(x,y,z) = K(x',y',z') ⇔ D(t) = 0. -/
noncomputable def Dp (x y z x' y' z' : ℕ) : ℤ[X] :=
  Pi4 (x + y) (y + z) (x' + y' + z') y' - Pi4 (x' + y') (y' + z') (x + y + z) y

lemma Dp_anti (x y z x' y' z' : ℕ) : Dp x y z x' y' z' = -Dp x' y' z' x y z := by
  unfold Dp; ring

lemma Dp_swap1 (x y z x' y' z' : ℕ) : Dp x y z x' y' z' = Dp z y x x' y' z' := by
  unfold Dp Pi4
  rw [show z + y + x = x + y + z by omega, show z + y = y + z by omega,
    show y + x = x + y by omega]
  ring

lemma Dp_swap2 (x y z x' y' z' : ℕ) : Dp x y z x' y' z' = Dp x y z z' y' x' := by
  unfold Dp Pi4
  rw [show z' + y' + x' = x' + y' + z' by omega, show z' + y' = y' + z' by omega,
    show y' + x' = x' + y' by omega]
  ring

/-- Ha f ≡ ε·X^k (mod X^(k+1)), akkor f = X^k (ε + X·G). -/
lemma of_quot {f : ℤ[X]} {k : ℕ} {ε : ℤ}
    (h : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) f =
      (ε : ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ (k + 1)}) *
        (Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) X) ^ k) :
    ∃ G : ℤ[X], f = X ^ k * (Polynomial.C ε + X * G) := by
  have h2 : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) (f - Polynomial.C ε * X ^ k) = 0 := by
    rw [map_sub, map_mul, map_pow, h]
    simp
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  obtain ⟨G, hG⟩ := h2
  exact ⟨G, by linear_combination hG⟩

lemma quot_X_pow {k : ℕ} :
    (Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) X) ^ (k + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

lemma quot_Dp (I : Ideal ℤ[X]) (x y z x' y' z' : ℕ) :
    Ideal.Quotient.mk I (Dp x y z x' y' z') =
      (1 - Ideal.Quotient.mk I X ^ (x + y)) * (1 - Ideal.Quotient.mk I X ^ (y + z)) *
        (1 - Ideal.Quotient.mk I X ^ (x' + y' + z')) * (1 - Ideal.Quotient.mk I X ^ y') -
      (1 - Ideal.Quotient.mk I X ^ (x' + y')) * (1 - Ideal.Quotient.mk I X ^ (y' + z')) *
        (1 - Ideal.Quotient.mk I X ^ (x + y + z)) * (1 - Ideal.Quotient.mk I X ^ y) := by
  simp [Dp, Pi4]

/-- 1. eset: y < y′. A legalsó tag +X^y. -/
lemma core_y {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hz : 1 ≤ z) (hx' : 1 ≤ x') (hz' : 1 ≤ z') (hy : y < y') :
    ∃ G : ℤ[X], Dp x y z x' y' z' = X ^ y * (Polynomial.C 1 + X * G) := by
  apply of_quot
  have hz0 := @quot_X_pow y
  rw [quot_Dp]
  generalize Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (y + 1)}) X = ξ at hz0 ⊢
  have v : ∀ n, y + 1 ≤ n → ξ ^ n = 0 := fun n hn => pow_eq_zero_of_le hn hz0
  rw [v (x + y + z) (by omega), v (x' + y' + z') (by omega), v (x' + y') (by omega),
    v (y' + z') (by omega), v y' (by omega), v (x + y) (by omega), v (y + z) (by omega)]
  push_cast
  ring


/-- 2a. eset: y = y′, x < x′, x < z. A legalsó tag -X^(x+y). -/
lemma core_x_lt {x y z x' z' : ℕ} (hy : 1 ≤ y) (hxx : x < x') (hxz : x < z) (hxz' : x' ≤ z') :
    ∃ G : ℤ[X], Dp x y z x' y z' = X ^ (x + y) * (Polynomial.C (-1) + X * G) := by
  apply of_quot
  have hz0 := @quot_X_pow (x + y)
  rw [quot_Dp]
  generalize Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (x + y + 1)}) X = ξ at hz0 ⊢
  have v : ∀ n, x + y + 1 ≤ n → ξ ^ n = 0 := fun n hn => pow_eq_zero_of_le hn hz0
  rw [v (x + y + z) (by omega), v (x' + y + z') (by omega), v (x' + y) (by omega),
    v (y + z') (by omega), v (y + z) (by omega)]
  have h1 : ξ ^ (x + y) * ξ ^ y = 0 := by rw [← pow_add]; exact v _ (by omega)
  push_cast
  linear_combination h1

/-- 2b. eset: y = y′, x < x′, x = z. A legalsó tag -2·X^(x+y). -/
lemma core_x_eq {x y x' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxx : x < x') (hxz' : x' ≤ z') :
    ∃ G : ℤ[X], Dp x y x x' y z' = X ^ (x + y) * (Polynomial.C (-2) + X * G) := by
  apply of_quot
  have hz0 := @quot_X_pow (x + y)
  rw [quot_Dp, show y + x = x + y by omega]
  generalize Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (x + y + 1)}) X = ξ at hz0 ⊢
  have v : ∀ n, x + y + 1 ≤ n → ξ ^ n = 0 := fun n hn => pow_eq_zero_of_le hn hz0
  rw [v (x + y + x) (by omega), v (x' + y + z') (by omega), v (x' + y) (by omega),
    v (y + z') (by omega)]
  have h1 : ξ ^ (x + y) * ξ ^ y = 0 := by rw [← pow_add]; exact v _ (by omega)
  have h2 : ξ ^ (x + y) * ξ ^ (x + y) = 0 := by rw [← pow_add]; exact v _ (by omega)
  push_cast
  linear_combination (1 - ξ ^ y) * h2 + 2 * h1

/-- 3. eset: y = y′, x = x′, z < z′. A legalsó tag -X^(y+z). -/
lemma core_z {x y z z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hzz : z < z') :
    ∃ G : ℤ[X], Dp x y z x y z' = X ^ (y + z) * (Polynomial.C (-1) + X * G) := by
  apply of_quot
  have hz0 := @quot_X_pow (y + z)
  rw [quot_Dp]
  generalize Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (y + z + 1)}) X = ξ at hz0 ⊢
  have v : ∀ n, y + z + 1 ≤ n → ξ ^ n = 0 := fun n hn => pow_eq_zero_of_le hn hz0
  rw [v (x + y + z) (by omega), v (x + y + z') (by omega), v (y + z') (by omega)]
  have h1 : ξ ^ (y + z) * ξ ^ y = 0 := by rw [← pow_add]; exact v _ (by omega)
  have h2 : ξ ^ (y + z) * ξ ^ (x + y) = 0 := by rw [← pow_add]; exact v _ (by omega)
  push_cast
  linear_combination h1 + h2 - ξ ^ y * h2


/-- A három eset együtt, rendezett hármasokra (x ≤ z, x′ ≤ z′, (y, x, z) lexikografikusan kisebb). -/
lemma core {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hx' : 1 ≤ x')
    (hz' : 1 ≤ z') (hxz : x ≤ z) (hxz' : x' ≤ z')
    (hlt : y < y' ∨ (y = y' ∧ x < x') ∨ (y = y' ∧ x = x' ∧ z < z')) :
    ∃ k : ℕ, ∃ ε : ℤ, ∃ G : ℤ[X], Dp x y z x' y' z' = X ^ k * (Polynomial.C ε + X * G) ∧
      (ε = 1 ∨ ε = -1 ∨ (ε = -2 ∧ y = y' ∧ x < x' ∧ x = z)) := by
  rcases hlt with hyy | ⟨rfl, hxx⟩ | ⟨rfl, rfl, hzz⟩
  · obtain ⟨G, hG⟩ := core_y (z := z) (x' := x') (z' := z') hx hz hx' hz' hyy
    exact ⟨y, 1, G, hG, Or.inl rfl⟩
  · rcases eq_or_lt_of_le hxz with heq | hlt'
    · subst heq
      obtain ⟨G, hG⟩ := core_x_eq (z' := z') hx hy hxx hxz'
      exact ⟨x + y, -2, G, hG, Or.inr (Or.inr ⟨rfl, rfl, hxx, rfl⟩)⟩
    · obtain ⟨G, hG⟩ := core_x_lt (z' := z') hy hxx hlt' hxz'
      exact ⟨x + y, -1, G, hG, Or.inr (Or.inl rfl)⟩
  · obtain ⟨G, hG⟩ := core_z (x := x) hx hy hzz
    exact ⟨y + z, -1, G, hG, Or.inr (Or.inl rfl)⟩

lemma Dp_minmax (x y z x' y' z' : ℕ) :
    Dp x y z x' y' z' = Dp (min x z) y (max x z) (min x' z') y' (max x' z') := by
  have e1 : Dp x y z x' y' z' = Dp (min x z) y (max x z) x' y' z' := by
    rcases le_total x z with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact Dp_swap1 _ _ _ _ _ _
  rw [e1]
  rcases le_total x' z' with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact Dp_swap2 _ _ _ _ _ _

/-- **2. és 3. lemma.** Ha a két hármas nem ugyanaz (az x ↔ z cserétől eltekintve), akkor
D = X^k (ε + X·G), ahol ε = ±1, vagy ε = ±2, és ez utóbbi csak akkor, ha y = y′ és a kisebb
oldalon x = z. -/
theorem trailing {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (hne : ¬(y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')))) :
    ∃ k : ℕ, ∃ ε : ℤ, ∃ G : ℤ[X], Dp x y z x' y' z' = X ^ k * (Polynomial.C ε + X * G) ∧
      (ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2) ∧
      (ε = 2 ∨ ε = -2 → y = y' ∧
        ((min x z < min x' z' ∧ x = z) ∨ (min x' z' < min x z ∧ x' = z'))) := by
  rw [Dp_minmax]
  have hm : 1 ≤ min x z := le_min hx hz
  have hm' : 1 ≤ min x' z' := le_min hx' hz'
  have hM : 1 ≤ max x z := le_trans hx (le_max_left _ _)
  have hM' : 1 ≤ max x' z' := le_trans hx' (le_max_left _ _)
  have hmM : min x z ≤ max x z := min_le_max
  have hmM' : min x' z' ≤ max x' z' := min_le_max
  have hlex : (y < y' ∨ (y = y' ∧ min x z < min x' z') ∨
      (y = y' ∧ min x z = min x' z' ∧ max x z < max x' z')) ∨
      (y' < y ∨ (y' = y ∧ min x' z' < min x z) ∨
      (y' = y ∧ min x' z' = min x z ∧ max x' z' < max x z)) := by
    by_contra hc
    apply hne
    omega
  rcases hlex with hlt | hgt
  · obtain ⟨k, ε, G, hG, hε⟩ := core hm hy hM hm' hM' hmM hmM' hlt
    refine ⟨k, ε, G, hG, by omega, ?_⟩
    intro h2
    rcases hε with rfl | rfl | ⟨rfl, hyy, hlt2, heq⟩
    · omega
    · omega
    · exact ⟨hyy, Or.inl ⟨hlt2, by omega⟩⟩
  · obtain ⟨k, ε, G, hG, hε⟩ := core hm' hy' hM' hm hM hmM' hmM hgt
    refine ⟨k, -ε, -G, ?_, by omega, ?_⟩
    · rw [Dp_anti, hG, map_neg]; ring
    · intro h2
      rcases hε with rfl | rfl | ⟨rfl, hyy, hlt2, heq⟩
      · omega
      · omega
      · exact ⟨hyy.symm, Or.inr ⟨hlt2, by omega⟩⟩


/-! ## 2. Az ütközés mint polinomgyök -/

lemma aeval_Dp (t : ℝ) (x y z x' y' z' : ℕ) :
    aeval t (Dp x y z x' y' z') =
      (1 - t ^ (x + y)) * (1 - t ^ (y + z)) * (1 - t ^ (x' + y' + z')) * (1 - t ^ y') -
      (1 - t ^ (x' + y')) * (1 - t ^ (y' + z')) * (1 - t ^ (x + y + z)) * (1 - t ^ y) := by
  simp [Dp, Pi4]

lemma Dp_root {t : ℝ} (ht : |t| < 1) {x y z x' y' z' : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hy' : 1 ≤ y') (hz' : 1 ≤ z') (h : K t x y z = K t x' y' z') :
    aeval t (Dp x y z x' y' z') = 0 := by
  rw [aeval_Dp]
  have d1 := (pos_one_sub_pow ht (n := x + y + z) (by omega)).ne'
  have d2 := (pos_one_sub_pow ht hy).ne'
  have d3 := (pos_one_sub_pow ht (n := x' + y' + z') (by omega)).ne'
  have d4 := (pos_one_sub_pow ht hy').ne'
  unfold K at h
  rw [div_eq_div_iff (mul_ne_zero d1 d2) (mul_ne_zero d3 d4)] at h
  linear_combination h

lemma one_sub_inv_pow {u t : ℝ} (hut : u * t = 1) (n : ℕ) : 1 - u ^ n = -(u ^ n) * (1 - t ^ n) := by
  have : u ^ n * t ^ n = 1 := by rw [← mul_pow, hut, one_pow]
  linear_combination -this

/-- K szimmetrikus t ↔ 1/t-re, ezért az ütközés 1/t-nél is ütközés. -/
lemma Dp_root_inv {t : ℝ} (ht0 : t ≠ 0) {x y z x' y' z' : ℕ}
    (h : aeval t (Dp x y z x' y' z') = 0) : aeval t⁻¹ (Dp x y z x' y' z') = 0 := by
  rw [aeval_Dp] at h ⊢
  have hut : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
  rw [one_sub_inv_pow hut (x + y), one_sub_inv_pow hut (y + z), one_sub_inv_pow hut (x' + y' + z'),
    one_sub_inv_pow hut y', one_sub_inv_pow hut (x' + y'), one_sub_inv_pow hut (y' + z'),
    one_sub_inv_pow hut (x + y + z), one_sub_inv_pow hut y]
  linear_combination (t⁻¹ ^ (x + y) * t⁻¹ ^ (y + z) * t⁻¹ ^ (x' + y' + z') * t⁻¹ ^ y') * h

lemma Q_root {s : ℝ} (hs : s ≠ 0) {D G : ℤ[X]} {k : ℕ} {ε : ℤ}
    (hD : D = X ^ k * (Polynomial.C ε + X * G)) (h : aeval s D = 0) :
    aeval s (Polynomial.C ε + X * G) = 0 := by
  rw [hD, map_mul, map_pow, aeval_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hs)

/-! ## 3. Gauss-lemma és a racionális, illetve irracionális eset -/

lemma isPrimitive_of {R : ℤ[X]} {i j : ℕ} (h : Int.gcd (R.coeff i) (R.coeff j) = 1) :
    R.IsPrimitive := by
  intro c hc
  rw [C_dvd_iff_dvd_coeff] at hc
  have h1 : c.natAbs ∣ Int.gcd (R.coeff i) (R.coeff j) :=
    Int.dvd_gcd (Int.natAbs_dvd.mpr (hc i)) (Int.natAbs_dvd.mpr (hc j))
  rw [h, Nat.dvd_one] at h1
  exact Int.isUnit_iff_natAbs_eq.mpr h1

/-- Gauss-lemma, a konstans tagra: ha R primitív és R | Q ℚ fölött, akkor R(0) | Q(0). -/
lemma gauss_coeff0 {R Q : ℤ[X]} (hR : R.IsPrimitive)
    (h : R.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ)) : R.coeff 0 ∣ Q.coeff 0 := by
  obtain ⟨S, hS⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast R Q hR).mpr h
  exact ⟨S.coeff 0, by rw [hS, mul_coeff_zero]⟩

lemma aeval_map_rat (t : ℝ) (Q : ℤ[X]) : aeval t (Q.map (Int.castRingHom ℚ)) = aeval t Q := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

lemma isRoot_rat {Q : ℤ[X]} {s : ℚ} (h : aeval (s : ℝ) Q = 0) :
    (Q.map (Int.castRingHom ℚ)).IsRoot s := by
  have h2 : aeval (algebraMap ℚ ℝ s) Q = 0 := by simpa using h
  rw [aeval_algebraMap_apply] at h2
  have h3 : aeval s Q = 0 := (map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp h2
  rw [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
  exact h3

lemma natAbs_le_two {p ε : ℤ} (hε : ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2) (h : p ∣ ε) :
    p.natAbs ≤ 2 ∧ (p.natAbs = 2 → ε = 2 ∨ ε = -2) := by
  obtain ⟨c, hc⟩ := h
  have hn := congrArg Int.natAbs hc
  rw [Int.natAbs_mul] at hn
  have hε' : ε.natAbs = 1 ∨ ε.natAbs = 2 := by rcases hε with rfl | rfl | rfl | rfl <;> simp
  have hc0 : c.natAbs ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hn; omega
  have hle : p.natAbs ≤ p.natAbs * c.natAbs := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc0)
  refine ⟨by omega, fun h2 => ?_⟩
  have h3 : ε.natAbs = 2 := by omega
  rcases hε with h | h | h | h
  · rw [h] at h3; simp at h3
  · rw [h] at h3; simp at h3
  · exact Or.inl h
  · exact Or.inr h

/-- Racionális t: az 1/t gyökből (Gauss-lemma) t = ±1/2, és ε = ±2. -/
lemma rat_case {Q : ℤ[X]} {ε : ℤ} (hQ0 : Q.coeff 0 = ε) (hε : ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2)
    {r : ℚ} (hr0 : r ≠ 0) (hr1 : |r| < 1) (hroot : aeval ((r : ℝ)⁻¹) Q = 0) :
    (r = 1 / 2 ∨ r = -1 / 2) ∧ (ε = 2 ∨ ε = -2) := by
  set s : ℚ := r⁻¹ with hs
  have hroot' : (Q.map (Int.castRingHom ℚ)).IsRoot s := isRoot_rat (s := s) (by rw [hs, Rat.cast_inv]; exact hroot)
  have hq0 : (s.den : ℚ) ≠ 0 := by have := s.den_pos; positivity
  have hps : (s.num : ℚ) = s * s.den := by
    have := Rat.num_div_den s
    field_simp at this
    linarith
  let R : ℤ[X] := Polynomial.C (s.den : ℤ) * X - Polynomial.C s.num
  have hR0 : R.coeff 0 = -s.num := by
    simp only [R, coeff_sub, coeff_C_mul, coeff_X_zero, coeff_C_zero]; ring
  have hR1 : R.coeff 1 = s.den := by
    simp only [R, coeff_sub, coeff_C_mul, coeff_X_one, coeff_C]; norm_num
  have hprim : R.IsPrimitive := by
    refine isPrimitive_of (i := 1) (j := 0) ?_
    rw [hR1, hR0, Int.gcd_neg, Int.gcd_comm]
    exact s.reduced
  have hdvd : R.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
    have h1 : R.map (Int.castRingHom ℚ) = Polynomial.C (s.den : ℚ) * (X - Polynomial.C s) := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X]
      simp only [eq_intCast, Int.cast_natCast]
      rw [hps, mul_sub, ← C_mul, mul_comm (s.den : ℚ) s]
    rw [h1]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq0)).mul_left_dvd.mpr
      (dvd_iff_isRoot.mpr hroot')
  have hpe : s.num ∣ ε := by
    have := gauss_coeff0 hprim hdvd
    rw [hR0, hQ0] at this
    exact neg_dvd.mp this
  obtain ⟨hp2, hpε⟩ := natAbs_le_two hε hpe
  -- |s| > 1, ezért |num| > den ≥ 1
  have hs1 : 1 < |s| := by
    rw [hs, abs_inv]
    exact one_lt_inv₀ (abs_pos.mpr hr0) |>.mpr hr1
  have hgt : (s.den : ℚ) < |(s.num : ℚ)| := by
    rw [hps, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < s.den)]
    have : (0 : ℚ) < s.den := by positivity
    nlinarith
  have hgt' : (s.den : ℤ) < |s.num| := by exact_mod_cast hgt
  rw [Int.abs_eq_natAbs] at hgt'
  have hd1 := s.den_pos
  have hnum : s.num.natAbs = 2 := by omega
  have hden : s.den = 1 := by omega
  refine ⟨?_, hpε hnum⟩
  have hs2 : s = s.num := by rw [hps, hden]; simp
  rcases Int.natAbs_eq s.num with h | h <;> rw [hnum] at h
  · left
    have : r = s⁻¹ := by rw [hs, inv_inv]
    rw [this, hs2, h]; norm_num
  · right
    have : r = s⁻¹ := by rw [hs, inv_inv]
    rw [this, hs2, h]; norm_num


/-- Irracionális t, primitív minimálpolinom d·t² + e·t + d: a Gauss-lemmából |d| ≤ 2. -/
lemma irr_case {Q : ℤ[X]} {ε : ℤ} (hQ0 : Q.coeff 0 = ε) (hε : ε = 1 ∨ ε = -1 ∨ ε = 2 ∨ ε = -2)
    {t : ℝ} (hQt : aeval t Q = 0) (hirr : ∀ r : ℚ, (r : ℝ) ≠ t) {d e : ℤ} (hd : d ≠ 0)
    (hde : Int.gcd d e = 1) (hroot : (d : ℝ) * t ^ 2 + e * t + d = 0) : d.natAbs ≤ 2 := by
  let R : ℤ[X] := Polynomial.C d * X ^ 2 + Polynomial.C e * X + Polynomial.C d
  have hR0 : R.coeff 0 = d := by
    simp only [R, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_zero, coeff_C_zero]; simp
  have hR1 : R.coeff 1 = e := by
    simp only [R, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_one, coeff_C]; simp
  have hprim : R.IsPrimitive := isPrimitive_of (i := 0) (j := 1) (by rw [hR0, hR1]; exact hde)
  have hRm : R.map (Int.castRingHom ℚ) =
      Polynomial.C (d : ℚ) * X ^ 2 + Polynomial.C (e : ℚ) * X + Polynomial.C (d : ℚ) := by
    simp only [R, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    simp only [eq_intCast]
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hdeg : (R.map (Int.castRingHom ℚ)).natDegree = 2 := by rw [hRm]; exact natDegree_quadratic hdq
  have hRne : R.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hRroot : aeval t (R.map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_map_rat]
    simp only [R, map_add, map_mul, map_pow, aeval_C, aeval_X]
    simp only [eq_intCast]
    linear_combination hroot
  have hint : IsIntegral ℚ t := IsAlgebraic.isIntegral ⟨_, hRne, hRroot⟩
  have h2 : 2 ≤ (minpoly ℚ t).natDegree := by
    refine (minpoly.two_le_natDegree_iff hint).mpr ?_
    rintro ⟨r, hr⟩
    exact hirr r (by simpa using hr)
  obtain ⟨w, hw⟩ := minpoly.dvd ℚ t hRroot
  obtain ⟨v, hv⟩ := minpoly.dvd ℚ t (show aeval t (Q.map (Int.castRingHom ℚ)) = 0 by
    rw [aeval_map_rat]; exact hQt)
  have hw0 : w ≠ 0 := by intro h0; rw [h0, mul_zero] at hw; exact hRne hw
  have hwdeg : w.natDegree = 0 := by
    have := natDegree_mul (minpoly.ne_zero hint) hw0
    rw [← hw, hdeg] at this
    omega
  have hwC := eq_C_of_natDegree_eq_zero hwdeg
  generalize w.coeff 0 = c at hwC
  have hc0 : c ≠ 0 := by intro h0; rw [h0, map_zero] at hwC; exact hw0 hwC
  have hdvd : R.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
    refine ⟨Polynomial.C c⁻¹ * v, ?_⟩
    rw [hv, hw, hwC]
    have : Polynomial.C c * Polynomial.C c⁻¹ = (1 : ℚ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
    linear_combination (-(minpoly ℚ t) * v) * this
  have hdε : d ∣ ε := by
    have := gauss_coeff0 hprim hdvd
    rwa [hR0, hQ0] at this
  exact (natAbs_le_two hε hdε).1

/-! ## 4. Pozitív t: monotonitás (a −2-es eset kizárása) -/

lemma C_lt_succ {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x y z : ℕ} (hx : 1 ≤ x) (hz : 1 ≤ z) :
    C t x y z < C t (x + 1) y z := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  have hd1 := pos_one_sub_pow ht (n := x + y + z) (by omega)
  have hd2 := pos_one_sub_pow ht (n := x + 1 + y + z) (by omega)
  have hzz := pos_one_sub_pow ht hz
  unfold C
  rw [div_lt_div_iff₀ hd1 hd2]
  have e1 : t ^ (x + 1) = t * t ^ x := by ring
  have e2 : t ^ (x + 1 + y + z) = t * t ^ (x + y + z) := by ring
  have hlt : t ^ (x + y + z) < t ^ x := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  rw [e1, e2]
  have key : 0 < (1 - t ^ z) * ((1 - t) * (t ^ x - t ^ (x + y + z))) :=
    mul_pos hzz (mul_pos (by linarith) (by linarith))
  nlinarith [key]

lemma C_lt_of_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x x' y z : ℕ} (hx : 1 ≤ x) (hz : 1 ≤ z)
    (h : x < x') : C t x y z < C t x' y z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction d with
  | zero => simpa using C_lt_succ (y := y) h0 h1 hx hz
  | succ n ih =>
    have := C_lt_succ (y := y) h0 h1 (x := x + n + 1) (by omega) hz
    rw [show x + (n + 1) + 1 = x + n + 1 + 1 by omega]
    exact lt_trans (ih (by omega)) this

/-- Pozitív t-nél a −2-es eset nem lehet ütközés: C(m, m) < C(m′, M′), ha m < m′ ≤ M′. -/
lemma pos_no_two {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x y z x' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hx' : 1 ≤ x') (hz' : 1 ≤ z') (h : K t x y z = K t x' y z')
    (hs : (min x z < min x' z' ∧ x = z) ∨ (min x' z' < min x z ∧ x' = z')) : False := by
  have ht : |t| < 1 := by rw [abs_of_pos h0]; exact h1
  have hC := C_eq_of_K_eq ht h0.ne' hx hy hz hx' hz' h
  have key : ∀ {m m' M' : ℕ}, 1 ≤ m → m < m' → m' ≤ M' → C t m y m < C t m' y M' := by
    intro m m' M' hm hmm hmM
    have a1 := C_lt_of_lt (y := y) h0 h1 hm hm hmm
    have a2 := C_lt_of_lt (y := y) h0 h1 hm (by omega : 1 ≤ m') (by omega : m < M')
    rw [C_symm t m' y m] at a1
    rw [C_symm t M' y m'] at a2
    exact lt_trans a1 a2
  rcases hs with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
  · rw [C_minmax t x' y z'] at hC
    simp only [min_self] at hlt
    exact absurd hC (ne_of_lt (key hx hlt min_le_max))
  · rw [C_minmax t x y z] at hC
    simp only [min_self] at hlt
    exact absurd hC.symm (ne_of_lt (key hx' hlt min_le_max))

/-! ## 5. Az ablak-feltétel: (t² + 1)² ≥ 9t², azaz 0 < |t| ≤ 1/φ² -/

lemma window {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 1) (hw : 9 * t ^ 2 ≤ (t ^ 2 + 1) ^ 2)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z') (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  obtain ⟨ha, hb⟩ := abs_lt.mp ht
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · refine neg_injective hneg ha ?_ hx hy hz hx' hy' hz' h
    by_contra hc
    push Not at hc
    have h3 : t ^ 2 + 1 < -3 * t := by linarith
    nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ t ^ 2 + 1) h3]
  · refine pos_injective hpos hb ?_ hx hy hz hx' hy' hz' h
    by_contra hc
    push Not at hc
    have h3 : t ^ 2 + 1 < 3 * t := by linarith
    nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ t ^ 2 + 1) h3]


/-! ## 6. A tétel -/

/-- **Fő tétel (minden egész szabályra).** Ha t a B·t² + E·t + B = 0 egyenlet valós gyöke
(B, E egész, B ≠ 0) és |t| < 1, akkor K egyetlen értéke megadja y-t és az {x, z} párt. -/
theorem recip_quadratic_injective {B E : ℤ} (hB : B ≠ 0) {t : ℝ}
    (hroot : (B : ℝ) * t ^ 2 + E * t + B = 0) (ht : |t| < 1)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z') (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hB
    simpa using hroot
  by_contra hne
  obtain ⟨k, ε, G, hD, hε, hspec⟩ := trailing hx hy hz hx' hy' hz' hne
  have hQ0 : (Polynomial.C ε + X * G).coeff 0 = ε := by simp
  have hDt := Dp_root ht hy hz hy' hz' h
  have hQt := Q_root ht0 hD hDt
  have hQu := Q_root (inv_ne_zero ht0) hD (Dp_root_inv ht0 hDt)
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = t
  · -- racionális t: csak ±1/2 maradhat
    obtain ⟨r, rfl⟩ := hrat
    have hr0 : r ≠ 0 := by rintro rfl; exact ht0 (by simp)
    have hr1 : |r| < 1 := by
      have : ((|r| : ℚ) : ℝ) < 1 := by push_cast; exact ht
      exact_mod_cast this
    obtain ⟨hr, hε2⟩ := rat_case hQ0 hε hr0 hr1 hQu
    rcases hr with rfl | rfl
    · -- t = 1/2: a −2-es eset pozitív t-nél lehetetlen
      obtain ⟨hyy, hs⟩ := hspec hε2
      subst hyy
      exact pos_no_two (by norm_num) (by norm_num) hx hy hz hx' hz' h hs
    · -- t = -1/2: a 2-adikus tétel
      have e : (((-1 / 2 : ℚ)) : ℝ) = -1 / 2 := by push_cast; ring
      rw [e] at h
      exact hne (half_injective hx hy hz hx' hy' hz' h)
  · -- irracionális t: primitív alak d·t² + e·t + d, Gauss-lemmával |d| ≤ 2
    push Not at hrat
    have hg : 0 < Int.gcd B E := Int.gcd_pos_of_ne_zero_left E hB
    have hBd : B = B / (Int.gcd B E : ℤ) * (Int.gcd B E : ℤ) :=
      (Int.ediv_mul_cancel (Int.gcd_dvd_left B E)).symm
    have hEe : E = E / (Int.gcd B E : ℤ) * (Int.gcd B E : ℤ) :=
      (Int.ediv_mul_cancel (Int.gcd_dvd_right B E)).symm
    have hde : Int.gcd (B / (Int.gcd B E : ℤ)) (E / (Int.gcd B E : ℤ)) = 1 :=
      Int.gcd_div_gcd_div_gcd hg
    generalize B / (Int.gcd B E : ℤ) = d at hBd hde
    generalize E / (Int.gcd B E : ℤ) = e at hEe hde
    generalize Int.gcd B E = g at hg hBd hEe
    have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at hBd; exact hB hBd
    have hgR : (g : ℝ) ≠ 0 := by positivity
    have hroot' : (d : ℝ) * t ^ 2 + e * t + d = 0 := by
      have : (g : ℝ) * ((d : ℝ) * t ^ 2 + e * t + d) = 0 := by
        rw [hBd, hEe] at hroot; push_cast at hroot; linear_combination hroot
      exact (mul_eq_zero.mp this).resolve_left hgR
    have hd2 := irr_case hQ0 hε hQt hrat hd hde hroot'
    -- valós számolás: (e·t)² = d²(t² + 1)², ebből e² > 4d²
    have h1 : ((e : ℝ) * t) ^ 2 = (d : ℝ) ^ 2 * (t ^ 2 + 1) ^ 2 := by
      have : (e : ℝ) * t = -((d : ℝ) * (t ^ 2 + 1)) := by linear_combination hroot'
      rw [this]; ring
    have ht2 : 0 < t ^ 2 := by positivity
    have hd2r : (0 : ℝ) < (d : ℝ) ^ 2 := by have : (d : ℝ) ≠ 0 := by exact_mod_cast hd
                                            positivity
    have ht21 : t ^ 2 < 1 := by
      have := sq_abs t
      nlinarith [abs_nonneg t]
    have he4 : 4 * d ^ 2 < e ^ 2 := by
      have hpos : 0 < (1 - t ^ 2) * (1 - t ^ 2) := mul_pos (by linarith) (by linarith)
      have h3 : (4 * (d : ℝ) ^ 2) * t ^ 2 < (e : ℝ) ^ 2 * t ^ 2 := by
        have : (e : ℝ) ^ 2 * t ^ 2 = (d : ℝ) ^ 2 * (t ^ 2 + 1) ^ 2 := by rw [← h1]; ring
        rw [this]
        nlinarith [mul_pos hd2r hpos]
      have h4 : (4 : ℝ) * d ^ 2 < e ^ 2 := lt_of_mul_lt_mul_right h3 ht2.le
      exact_mod_cast h4
    -- egészek: |d| ≤ 2 és e² > 4d² ⇒ e² ≥ 9d² (a |d| = 2, |e| = 5 eset racionális t-t adna)
    have hsq : 9 * d ^ 2 ≤ e ^ 2 := by
      have hnd : d.natAbs = 1 ∨ d.natAbs = 2 := by
        have := Int.natAbs_ne_zero.mpr hd; omega
      have hN : 4 * d.natAbs ^ 2 < e.natAbs ^ 2 := by
        have := he4; rw [← Int.natAbs_sq d, ← Int.natAbs_sq e] at this; exact_mod_cast this
      suffices hS : 9 * d.natAbs ^ 2 ≤ e.natAbs ^ 2 by
        rw [← Int.natAbs_sq d, ← Int.natAbs_sq e]; exact_mod_cast hS
      rcases hnd with hn1 | hn2
      · rw [hn1] at hN ⊢
        have : 3 ≤ e.natAbs := by
          by_contra hc
          have h2 := Nat.pow_le_pow_left (show e.natAbs ≤ 2 by omega) 2
          norm_num at hN h2
          omega
        nlinarith
      · rw [hn2] at hN ⊢
        have hodd : ¬ 2 ∣ e.natAbs := by
          intro h2
          have := Int.dvd_gcd (Int.ofNat_dvd_left.mpr (by rw [hn2] : 2 ∣ d.natAbs))
            (Int.ofNat_dvd_left.mpr h2)
          rw [hde] at this
          omega
        have h5 : 5 ≤ e.natAbs := by
          by_contra hc
          have h2 := Nat.pow_le_pow_left (show e.natAbs ≤ 4 by omega) 2
          norm_num at hN h2
          omega
        rcases (by omega : e.natAbs = 5 ∨ 7 ≤ e.natAbs) with h5' | h7
        · exfalso
          have hd4 : d ^ 2 = 4 := by rw [← Int.natAbs_sq, hn2]; norm_num
          have he25 : e ^ 2 = 25 := by rw [← Int.natAbs_sq, h5']; norm_num
          have hd4r : (d : ℝ) ^ 2 = 4 := by exact_mod_cast hd4
          have hreal : 4 * t ^ 2 + ((d * e : ℤ) : ℝ) * t + 4 = 0 := by
            push_cast
            linear_combination (d : ℝ) * hroot' - (t ^ 2 + 1) * hd4r
          have hde10 : d * e = 10 ∨ d * e = -10 := by
            have : (d * e - 10) * (d * e + 10) = 0 := by
              linear_combination e ^ 2 * hd4 + 4 * he25
            rcases mul_eq_zero.mp this with h0 | h0
            · left; linarith
            · right; linarith
          obtain ⟨ha, hb⟩ := abs_lt.mp ht
          rcases hde10 with h10 | h10 <;> rw [h10] at hreal <;> push_cast at hreal
          · have : (2 * t + 1) * (t + 2) = 0 := by linear_combination hreal / 2
            rcases mul_eq_zero.mp this with h0 | h0
            · exact hrat (-1 / 2) (by push_cast; linarith)
            · linarith
          · have : (2 * t - 1) * (t - 2) = 0 := by linear_combination hreal / 2
            rcases mul_eq_zero.mp this with h0 | h0
            · exact hrat (1 / 2) (by push_cast; linarith)
            · linarith
        · nlinarith
    -- 9d² ≤ e² ⇒ (t² + 1)² ≥ 9t²: t az ablakban van
    have hw : 9 * t ^ 2 ≤ (t ^ 2 + 1) ^ 2 := by
      have hsqr : (9 : ℝ) * d ^ 2 ≤ e ^ 2 := by exact_mod_cast hsq
      have : (d : ℝ) ^ 2 * (9 * t ^ 2) ≤ (d : ℝ) ^ 2 * (t ^ 2 + 1) ^ 2 := by
        have e2 : (e : ℝ) ^ 2 * t ^ 2 = (d : ℝ) ^ 2 * (t ^ 2 + 1) ^ 2 := by rw [← h1]; ring
        nlinarith [mul_le_mul_of_nonneg_right hsqr ht2.le]
      exact le_of_mul_le_mul_left this hd2r
    exact hne (window ht0 ht hw hx hy hz hx' hy' hz' h)

/-- **Minden egész szabály** x² = a·x + b (b ≠ 0): t = β/α kielégíti a
b·t² + (a² + 2b)·t + b = 0 egyenletet. -/
theorem integer_rule_injective {a b : ℤ} (hb : b ≠ 0) {t : ℝ}
    (hroot : (b : ℝ) * t ^ 2 + ((a : ℝ) ^ 2 + 2 * b) * t + b = 0) (ht : |t| < 1)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z') (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) :=
  recip_quadratic_injective (E := a ^ 2 + 2 * b) hb (by push_cast; exact hroot) ht
    hx hy hz hx' hy' hz' h

/-- Ugyanez a két iránnyal kimondva: α és β az x² = a·x + b szabály két gyöke
(α + β = a, α·β = -b), |β| < |α|, és t = β/α. -/
theorem rule_injective {a b : ℤ} (hb : b ≠ 0) {α β : ℝ} (hsum : α + β = a) (hprod : α * β = -b)
    (hlt : |β| < |α|) {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K (β / α) x y z = K (β / α) x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have hα : α ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlt; exact (abs_nonneg β).not_gt hlt
  refine integer_rule_injective (a := a) hb ?_ ?_ hx hy hz hx' hy' hz' h
  · have hb' : (b : ℝ) = -(α * β) := by linarith
    rw [hb', ← hsum]
    field_simp
    ring
  · rw [abs_div, div_lt_one (abs_pos.mpr hα)]
    exact hlt


/-- Példa az ablakon kívülről: x² = 3x − 2 (irányai 2 és 1, t = 1/2 > 1/φ²). -/
theorem three_minus_two_injective {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K (1 / 2) x y z = K (1 / 2) x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) :=
  integer_rule_injective (a := 3) (b := -2) (by norm_num) (by norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num) hx hy hz hx' hy' hz' h

/-- A Fibonacci-szabály a két iránnyal: α = φ, β = -1/φ (x² = x + 1). -/
theorem fibonacci_rule_injective {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K ((1 - Real.sqrt 5) / (1 + Real.sqrt 5)) x y z =
      K ((1 - Real.sqrt 5) / (1 + Real.sqrt 5)) x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5b : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have e : (1 - Real.sqrt 5) / (1 + Real.sqrt 5) = ((1 - Real.sqrt 5) / 2) / ((1 + Real.sqrt 5) / 2) := by
    field_simp
  rw [e] at h
  refine rule_injective (a := 1) (b := 1) one_ne_zero (by push_cast; ring) (by push_cast; nlinarith)
    ?_ hx hy hz hx' hy' hz' h
  rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
  linarith

end KettosviszonyAblak
