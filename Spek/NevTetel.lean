/-
  NevTetel.lean
  Egy különbség, két irány, egy invariáns → φ.

  A `MiertElso` három feltételét (egész, megfordítható, valódi irányok) itt nem feltesszük, hanem levezetjük egyetlen
  dologból: van egy számsor, amely mindkét irányban egész, és arányokból álló, véges emlékezetű szabályt követ.
  L1: a szabály együtthatói egészek.  L2: az utolsó együttható ±1.  L3: két iránynál a növekedés valódi irányú.
  A kérés, a sorrend és az alapgondolat Molnár Gáboré (2026-12-26). Bizonyítás, formalizálás: Opus (Claude, Anthropic).
  Rokon ismert tétel: Fatou (1906). Hogy a természet az elsőt választja, továbbra is axióma.
-/
import Mathlib.Data.Int.Fib.Basic
import Spek.MiertElso

namespace NevTetel

open Polynomial
open Real (goldenRatio)

set_option autoImplicit false
set_option linter.deprecated false

/-! ### 0. A sor és a szabálya -/

section
variable (R : Type*) [CommRing R]

/-- Eltolás s lépéssel a kétirányú sorokon. -/
def sh (s : ℤ) : Module.End R (ℤ → R) where
  toFun f k := f (k + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

variable {R : Type*} [CommRing R]

lemma sh_pow (s : ℤ) (i : ℕ) (f : ℤ → R) (k : ℤ) : ((sh R s) ^ i) f k = f (k + i * s) := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((sh R s) ^ i) f (k + s) = _
    rw [ih]; congr 1; push_cast; ring

/-- A szabály hatása: Σ aᵢ·f(k + i·s). -/
lemma ap (s : ℤ) (p : R[X]) (f : ℤ → R) (k : ℤ) :
    (aeval (sh R s) p) f k = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * f (k + i * s) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, sh_pow, smul_eq_mul]

/-- A sor arányokban olvasva. -/
def cs (x : ℤ → ℤ) : ℤ → ℚ := fun k => x k

lemma cast_ap (s : ℤ) (p : ℤ[X]) (x : ℤ → ℤ) :
    aeval (sh ℚ s) (p.map (Int.castRingHom ℚ)) (cs x) = cs (aeval (sh ℤ s) p x) := by
  funext k
  unfold cs
  rw [ap, ap, natDegree_map_eq_of_injective Int.cast_injective]
  push_cast
  simp

/-- q a sor legrövidebb szabálya: normált, teljesül, és minden teljesülő szabálynak osztója. -/
structure Legrovidebb (x : ℤ → ℤ) (q : ℚ[X]) : Prop where
  monic : q.Monic
  all : aeval (sh ℚ 1) q (cs x) = 0
  oszt : ∀ p, aeval (sh ℚ 1) p (cs x) = 0 → q ∣ p

/-- Ha van szabály, akkor van legrövidebb is. -/
theorem van_legrovidebb {x : ℤ → ℤ} {p : ℚ[X]} (hp : p ≠ 0) (h : aeval (sh ℚ 1) p (cs x) = 0) :
    ∃ q, Legrovidebb x q := by
  let I : Ideal ℚ[X] :=
    { carrier := {p | aeval (sh ℚ 1) p (cs x) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq] at *
        rw [smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero] }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have mem : ∀ p, aeval (sh ℚ 1) p (cs x) = 0 ↔ g ∣ p := fun p => by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hg]; rfl
  have g0 : g ≠ 0 := by
    rintro rfl; exact hp (zero_dvd_iff.mp ((mem p).mp h))
  have as : Associated (g * C g.leadingCoeff⁻¹) g := by
    refine associated_mul_unit_left g _ (isUnit_C.mpr ?_)
    exact (inv_ne_zero (leadingCoeff_ne_zero.mpr g0)).isUnit
  exact ⟨g * C g.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv g0, (mem _).mpr as.symm.dvd,
    fun p hp => as.dvd.trans ((mem p).mp hp)⟩

/-- A legrövidebb szabály a 0-t nem tartalmazza aránynak: mindkét irányban lehet lépni. -/
lemma coeff_ne {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) : q.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr h0
  have r0 : r ≠ 0 := by rintro rfl; exact h.monic.ne_zero (by rw [hr, mul_zero])
  have e : aeval (sh ℚ 1) r (cs x) = 0 := by
    have := h.all
    rw [hr, map_mul, aeval_X, Module.End.mul_apply] at this
    funext k
    have := congrFun this (k - 1)
    simpa [sh] using this
  have := degree_le_of_dvd (h.oszt r e) r0
  rw [hr, degree_mul, degree_X, degree_eq_natDegree r0] at this
  have : 1 + r.natDegree ≤ r.natDegree := by exact_mod_cast this
  omega

/-- Ha egy ablakban minden tag 0, a sor mindenütt 0. -/
lemma zero_of_window {q : ℚ[X]} (m : q.Monic) (h0 : q.coeff 0 ≠ 0) {f : ℤ → ℚ}
    (hf : aeval (sh ℚ 1) q f = 0) (w : ∀ i : ℕ, i < q.natDegree → f i = 0) : f = 0 := by
  have rule : ∀ k : ℤ, ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * f (k + i) = 0 := fun k => by
    have := congrFun hf k
    rw [ap] at this; simpa using this
  have P : ∀ k : ℤ, ∀ i : ℕ, i < q.natDegree → f (k + i) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using w
    | succ k ih =>
      intro i hi
      rcases Nat.lt_or_ge (i + 1) q.natDegree with h | h
      · have := ih (i + 1) h
        rw [← this]; congr 1; push_cast; ring
      · have e : i + 1 = q.natDegree := by omega
        have := rule k
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by rw [ih j (Finset.mem_range.mp hj), mul_zero]),
          zero_add, m.coeff_natDegree, one_mul] at this
        rw [← this, ← e]; congr 1; push_cast; ring
    | pred k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · have := rule (-k - 1)
        rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun j hj => by
          have := ih j (Finset.mem_range.mp hj)
          rw [show (-(k : ℤ) - 1 + ((j + 1 : ℕ) : ℤ)) = -k + j by push_cast; ring, this, mul_zero]), zero_add] at this
        exact (mul_eq_zero.mp this).resolve_left h0
      · have := ih (i - 1) (by omega)
        rw [← this]; congr 1; push_cast [Nat.cast_sub h]; ring
  funext k
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · have := rule k
    rw [h, zero_add, Finset.sum_range_one] at this
    simpa using (mul_eq_zero.mp this).resolve_left h0
  · simpa using P k 0 h

/-! ### 1. A szabály rácsa -/

/-- Az egész sorok, amelyek a q szabályt követik. -/
def Racs (q : ℚ[X]) : Submodule ℤ (ℤ → ℤ) where
  carrier := {f | aeval (sh ℚ 1) q (cs f) = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [show cs (a + b) = cs a + cs b by funext k; simp [cs], map_add, ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [show cs 0 = 0 by funext k; simp [cs], map_zero]
  smul_mem' := fun c a ha => by
    simp only [Set.mem_setOf_eq] at *
    rw [show cs (c • a) = (c : ℚ) • cs a by funext k; simp [cs], map_smul, ha, smul_zero]

lemma racs_sh {q : ℚ[X]} (s : ℤ) {f : ℤ → ℤ} (hf : f ∈ Racs q) : sh ℤ s f ∈ Racs q := by
  change aeval (sh ℚ 1) q (cs (sh ℤ s f)) = 0
  funext k
  have := congrFun (show aeval (sh ℚ 1) q (cs f) = 0 from hf) (k + s)
  rw [ap] at this ⊢
  simp only [Pi.zero_apply] at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cs, sh, LinearMap.coe_mk, AddHom.coe_mk]
  congr 3; ring

lemma racs_fin {q : ℚ[X]} (m : q.Monic) (h0 : q.coeff 0 ≠ 0) : Module.Finite ℤ (Racs q) := by
  let W : Racs q →ₗ[ℤ] (Fin q.natDegree → ℤ) :=
    { toFun := fun f i => f.1 (i : ℕ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : cs f.1 = 0 := zero_of_window m h0 f.2 fun i hi => by
      have := congrFun hf ⟨i, hi⟩
      have : f.1 (i : ℤ) = 0 := this
      simp [cs, this]
    apply Subtype.ext
    funext k
    have := congrFun this k
    simpa [cs] using this
  have := isNoetherian_of_injective W inj
  infer_instance

/-- Minden egész eltolásra van egész, normált szabály. -/
lemma int_rule {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) (s : ℤ) :
    ∃ p : ℤ[X], p.Monic ∧ aeval (sh ℤ s) p x = 0 := by
  have := racs_fin h.monic (coeff_ne h)
  let T : Module.End ℤ (Racs q) := (sh ℤ s).restrict fun f hf => racs_sh s hf
  obtain ⟨p, mp, hp⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) T
  refine ⟨p, mp, ?_⟩
  have hp : aeval T p = 0 := hp
  have key : ∀ (r : ℤ[X]) (f : Racs q), ((aeval T r) f).1 = aeval (sh ℤ s) r f.1 := by
    intro r f
    have pw : ∀ i : ℕ, ((T ^ i) f).1 = ((sh ℤ s) ^ i) f.1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, ← pw]; rfl
  have := key p ⟨x, h.all⟩
  rw [hp] at this
  exact this.symm

/-! ### 2. A három lépés -/

/-- **L1. Egy különbség → egész szabály.** Ha a sor tagjai egészek, a legrövidebb szabálya is egész. -/
theorem L1 {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) :
    ∃ P : ℤ[X], P.Monic ∧ P.map (Int.castRingHom ℚ) = q := by
  obtain ⟨p, mp, hp⟩ := int_rule h 1
  have d : q ∣ p.map (algebraMap ℤ ℚ) := h.oszt _ (by
    change aeval (sh ℚ 1) (p.map (Int.castRingHom ℚ)) (cs x) = 0
    rw [cast_ap, hp]; funext k; simp [cs])
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mp d
  rw [h.monic.leadingCoeff, C_1, mul_one] at hP
  refine ⟨P, ?_, hP⟩
  exact monic_of_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    change (P.map (algebraMap ℤ ℚ)).Monic; rw [hP]; exact h.monic)

lemma reverse_rule {x : ℤ → ℤ} {p : ℤ[X]} (hp : aeval (sh ℤ (-1)) p x = 0) : aeval (sh ℤ 1) p.reverse x = 0 := by
  funext k
  rw [ap]
  have := congrFun hp (k + p.natDegree)
  rw [ap] at this
  simp only [Pi.zero_apply] at this ⊢
  rw [← this, ← Finset.sum_range_reflect (fun i => p.coeff i * x (k + p.natDegree + i * -1))]
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ p.reverse_natDegree_le))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ p.natDegree := by have := Finset.mem_range.mp hi; omega
    rw [coeff_reverse, revAt_le hi, show p.natDegree + 1 - 1 - i = p.natDegree - i by omega]
    congr 2
    push_cast [Nat.cast_sub hi]; ring
  · intro i _ hi
    have : p.reverse.natDegree < i := by
      by_contra hc; exact hi (Finset.mem_range.mpr (by omega))
    rw [coeff_eq_zero_of_natDegree_lt this, zero_mul]

/-- **L2. Két irány → az invariáns ±1.** Ha a sor visszafelé is egész, a szabály utolsó együtthatója ±1. -/
theorem L2 {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) :
    ∃ P : ℤ[X], P.Monic ∧ P.map (Int.castRingHom ℚ) = q ∧ IsUnit (P.coeff 0) := by
  obtain ⟨P, mP, hP⟩ := L1 h
  obtain ⟨p, mp, hp⟩ := int_rule h (-1)
  refine ⟨P, mP, hP, ?_⟩
  have d : P.map (Int.castRingHom ℚ) ∣ p.reverse.map (Int.castRingHom ℚ) := by
    rw [hP]
    refine h.oszt _ ?_
    rw [cast_ap, reverse_rule hp]; funext k; simp [cs]
  have d := (map_dvd_map _ Int.cast_injective mP).mp d
  obtain ⟨r, hr⟩ := d
  have c : P.coeff 0 * r.coeff 0 = 1 := by
    rw [← mul_coeff_zero, ← hr, coeff_zero_reverse, mp.leadingCoeff]
  exact IsUnit.of_mul_eq_one _ c

/-- **L3. Két iránynál a növekedés valódi.** Ha az emlékezet két szám, és van növekedés (akár komplex irányban
is), akkor mindkét irány valódi. -/
theorem L3 {P : ℤ[X]} (mP : P.Monic) (hu : IsUnit (P.coeff 0)) (h2 : P.natDegree = 2) {z : ℂ}
    (hz : (P.map (Int.castRingHom ℂ)).eval z = 0) (h1 : 1 < ‖z‖) : MiertElso.Szabaly P := by
  set b := P.coeff 1 with hb
  set c := P.coeff 0 with hc
  have l2 : P.coeff 2 = 1 := by rw [← h2]; exact mP.coeff_natDegree
  have hP : P = X ^ 2 + C b * X + C c := by
    rw [P.as_sum_range_C_mul_X_pow, h2]
    simp [Finset.sum_range_succ, l2, ← hb, ← hc]; ring
  have evC : z ^ 2 + b * z + c = 0 := by rw [hP] at hz; simpa using hz
  refine ⟨mP, hu, ?_⟩
  have evR : ∀ r : ℝ, (MiertElso.val P).eval r = r ^ 2 + b * r + c := fun r => by rw [MiertElso.val, hP]; simp
  have nd : (MiertElso.val P).natDegree = 2 := by rw [MiertElso.val, mP.natDegree_map, h2]
  by_cases hD : 0 ≤ (b : ℝ) ^ 2 - 4 * c
  · refine Splits.of_natDegree_eq_two (x := (-b + √((b : ℝ) ^ 2 - 4 * c)) / 2) nd ?_
    rw [evR]
    have := Real.sq_sqrt hD
    linear_combination this / 4
  · exfalso
    push Not at hD
    have c1 : (c : ℝ) = 1 := by
      rcases Int.isUnit_iff.mp hu with h | h
      · rw [h]; norm_num
      · rw [h] at hD; push_cast at hD; nlinarith [sq_nonneg (b : ℝ)]
    have re := congrArg Complex.re evC
    have im := congrArg Complex.im evC
    simp [pow_two] at re im
    rw [c1] at re hD
    have n : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have im' : z.im * (2 * z.re + b) = 0 := by linear_combination im
    rcases mul_eq_zero.mp im' with h | h
    · rw [h] at re
      nlinarith [sq_nonneg (2 * z.re + b)]
    · have u : z.re = -b / 2 := by linarith
      have : ‖z‖ ^ 2 = 1 := by
        rw [n]
        rw [u] at re ⊢
        linarith
      nlinarith

/-! ### 3. Összerakva -/

/-- **A név mint tétel.** Egész sor mindkét irányban, két irányból álló legrövidebb szabállyal: ha van növekedés,
az legalább φ. Semmit nem tettünk fel a szabály együtthatóiról. -/
theorem nev {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) (h2 : q.natDegree = 2) {z : ℂ}
    (hz : (q.map (algebraMap ℚ ℂ)).eval z = 0) (h1 : 1 < ‖z‖) :
    ∃ r : ℝ, (q.map (algebraMap ℚ ℝ)).eval r = 0 ∧ goldenRatio ≤ |r| := by
  obtain ⟨P, mP, hP, hu⟩ := L2 h
  have eC : q.map (algebraMap ℚ ℂ) = P.map (Int.castRingHom ℂ) := by
    rw [← hP, Polynomial.map_map]; congr 1
  have eR : q.map (algebraMap ℚ ℝ) = MiertElso.val P := by
    rw [← hP, Polynomial.map_map]; congr 1
  have n2 : P.natDegree = 2 := by rw [← h2, ← hP, mP.natDegree_map]
  rw [eC] at hz
  have hS := L3 mP hu n2 hz h1
  -- van valós arány, amelynek a nagysága nagyobb 1-nél
  have : ∃ ρ, MiertElso.Gyok P ρ ∧ 1 < |ρ| := by
    have hs := hS.valodi.map (algebraMap ℝ ℂ)
    have em : (MiertElso.val P).map (algebraMap ℝ ℂ) = P.map (Int.castRingHom ℂ) := by
      rw [MiertElso.val, Polynomial.map_map]; congr 1
    have mr : z ∈ ((MiertElso.val P).map (algebraMap ℝ ℂ)).roots := by
      rw [mem_roots ((mP.map _).map _).ne_zero, IsRoot, em]; exact hz
    rw [hS.valodi.roots_map] at mr
    obtain ⟨ρ, hρ, e⟩ := Multiset.mem_map.mp mr
    refine ⟨ρ, (MiertElso.mem_iff mP).mp hρ, ?_⟩
    rw [← e] at h1
    simpa using h1
  obtain ⟨ρ, g, h⟩ := this
  obtain ⟨r, hr, hg⟩ := MiertElso.main hS g h
  exact ⟨r, by rw [eR]; exact hr, hg⟩

/-- **Csak a Fibonacci.** Ha a növekedés pontosan φ nagyságú, a sor minden tagja az előző kettő összege, vagy ennek
váltakozó előjelű párja. -/
theorem csak_fibonacci {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) (h2 : q.natDegree = 2) {r : ℝ}
    (hr : (q.map (algebraMap ℚ ℝ)).eval r = 0) (hg : |r| = goldenRatio) :
    (∀ k, x (k + 2) = x (k + 1) + x k) ∨ (∀ k, x (k + 2) = -x (k + 1) + x k) := by
  obtain ⟨P, mP, hP, hu⟩ := L2 h
  have n2 : P.natDegree = 2 := by rw [← h2, ← hP, mP.natDegree_map]
  have l2 : P.coeff 2 = 1 := by rw [← n2]; exact mP.coeff_natDegree
  have rule : ∀ k, x (k + 2) = -P.coeff 1 * x (k + 1) - P.coeff 0 * x k := by
    intro k
    have a := h.all
    rw [← hP, cast_ap] at a
    have a := congrFun a k
    simp only [cs, Pi.zero_apply, Int.cast_eq_zero] at a
    rw [ap, n2] at a
    simp [Finset.sum_range_succ, l2] at a
    linarith
  have ev : r ^ 2 + P.coeff 1 * r + P.coeff 0 = 0 := by
    have e : q.map (algebraMap ℚ ℝ) = P.map (Int.castRingHom ℝ) := by
      rw [← hP, Polynomial.map_map]; congr 1
    rw [e, eval_map, eval₂_eq_sum_range, n2] at hr
    simp [Finset.sum_range_succ, l2] at hr
    linarith
  have irr := Real.goldenRatio_irrational
  have sol : ∀ m n : ℤ, (m : ℝ) * goldenRatio + n = 0 → m = 0 ∧ n = 0 := by
    intro m n hmn
    have m0 : m = 0 := by
      by_contra hm
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      apply irr
      refine ⟨-(n : ℚ) / m, ?_⟩
      push_cast
      rw [div_eq_iff hm']; linarith
    refine ⟨m0, ?_⟩
    rw [m0] at hmn; simpa using hmn
  have g := Real.goldenRatio_sq
  rcases abs_eq Real.goldenRatio_pos.le |>.mp hg with e | e
  · rw [e, g] at ev
    obtain ⟨a, b⟩ := sol (1 + P.coeff 1) (1 + P.coeff 0) (by push_cast; linarith)
    left; intro k; rw [rule, show P.coeff 1 = -1 by linarith, show P.coeff 0 = -1 by linarith]; ring
  · rw [e, neg_sq, g] at ev
    obtain ⟨a, b⟩ := sol (1 - P.coeff 1) (1 + P.coeff 0) (by push_cast; linarith)
    right; intro k; rw [rule, show P.coeff 1 = 1 by linarith, show P.coeff 0 = -1 by linarith]; ring

/-- **Egy iránnyal nincs növekedés:** a sor nagysága állandó. A kettő a legkevesebb. -/
theorem egy_irany {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) (h1 : q.natDegree = 1) (k : ℤ) :
    |x (k + 1)| = |x k| := by
  obtain ⟨P, mP, hP, hu⟩ := L2 h
  have n1 : P.natDegree = 1 := by rw [← h1, ← hP, mP.natDegree_map]
  have l1 : P.coeff 1 = 1 := by rw [← n1]; exact mP.coeff_natDegree
  have a := h.all
  rw [← hP, cast_ap] at a
  have a := congrFun a k
  simp only [cs, Pi.zero_apply, Int.cast_eq_zero] at a
  rw [ap, n1] at a
  simp [Finset.sum_range_succ, l1] at a
  rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at a
  · rw [show x (k + 1) = -x k by linarith, abs_neg]
  · rw [show x (k + 1) = x k by linarith]

/-- **Az invariáns.** Két iránynál, x(k+2) = m·x(k+1) + e·x(k) mellett, e = ±1-gyel a négyzetes alak nagysága
soha nem változik, az előjele e szerint vált. -/
theorem invarians {x : ℤ → ℤ} {m e : ℤ} (h : ∀ k, x (k + 2) = m * x (k + 1) + e * x k) (k : ℤ) :
    x (k + 2) ^ 2 - m * x (k + 1) * x (k + 2) - e * x (k + 1) ^ 2 =
      -e * (x (k + 1) ^ 2 - m * x k * x (k + 1) - e * x k ^ 2) := by
  rw [h k]; ring

/-- **Hosszabb emlékezet:** ha nincs forgás, ott is φ az alsó határ; az egész és a ±1 ott is magától jön. -/
theorem hosszabb {x : ℤ → ℤ} {q : ℚ[X]} (h : Legrovidebb x q) (hs : (q.map (algebraMap ℚ ℝ)).Splits) {ρ : ℝ}
    (hρ : (q.map (algebraMap ℚ ℝ)).eval ρ = 0) (h1 : 1 < |ρ|) :
    ∃ r : ℝ, (q.map (algebraMap ℚ ℝ)).eval r = 0 ∧ goldenRatio ≤ |r| := by
  obtain ⟨P, mP, hP, hu⟩ := L2 h
  have eR : q.map (algebraMap ℚ ℝ) = MiertElso.val P := by
    rw [← hP, Polynomial.map_map]; congr 1
  rw [eR] at hs hρ ⊢
  exact MiertElso.main ⟨mP, hu, hs⟩ hρ h1

/-- **A relativitás a „nincs forgás” helyett, 3+1 dimenzióban.** Egész, térben forgató Lorentz-lépés karakterisztikus
polinomja (x² − s·x + 1)(x² − t·x + 1), ahol s = λ + 1/λ > 2 a nyújtás, |t| ≤ 2 a térbeli forgás.
Ha a szorzat egész együtthatós, λ akkor is nagyobb φ-nél. -/
theorem relativitas {l t : ℝ} (hl : 1 < l) (ht : |t| ≤ 2) {a b : ℤ} (ha : (l + 1 / l) + t = a)
    (hb : (l + 1 / l) * t + 2 = b) : goldenRatio < l := by
  set s := l + 1 / l with hs
  have l0 : 0 < l := by linarith
  have s2 : 2 < s := by
    have : 0 < (l - 1) ^ 2 / l := div_pos (by nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]) l0
    have e : s - 2 = (l - 1) ^ 2 / l := by rw [hs]; field_simp; ring
    linarith
  obtain ⟨t1, t2⟩ := abs_le.mp ht
  have s9 : 9 / 4 ≤ s := by
    rcases t2.eq_or_lt with h | h
    · have : s = ((a - 2 : ℤ) : ℝ) := by push_cast; linarith
      rw [this] at s2 ⊢
      have : (3 : ℤ) ≤ a - 2 := by exact_mod_cast (by exact_mod_cast s2 : (2 : ℤ) < a - 2)
      have : (3 : ℝ) ≤ ((a - 2 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    · have p : (s - 2) * (2 - t) = ((2 * a - b - 2 : ℤ) : ℝ) := by push_cast; rw [← ha, ← hb]; ring
      have pos : 0 < (s - 2) * (2 - t) := mul_pos (by linarith) (by linarith)
      rw [p] at pos
      have : (1 : ℤ) ≤ 2 * a - b - 2 := by exact_mod_cast pos
      have : (1 : ℝ) ≤ ((2 * a - b - 2 : ℤ) : ℝ) := by exact_mod_cast this
      rw [← p] at this
      nlinarith
  by_contra hc
  push Not at hc
  have g := Real.goldenRatio_sq
  have g1 := Real.one_lt_goldenRatio
  -- s·l = l² + 1, és l ≤ φ mellett l² + 1 ≤ √5·l < (9/4)·l
  have e : s * l = l ^ 2 + 1 := by rw [hs]; field_simp
  have b : goldenRatio < 13 / 8 := by nlinarith
  nlinarith

/-- A kétirányú Fibonacci-sor valódi példa: legrövidebb szabálya x² − x − 1. -/
theorem fib_pelda : aeval (sh ℚ 1) (X ^ 2 - X - 1 : ℚ[X]) (cs Int.fib) = 0 := by
  funext k
  have := Int.fib_add_two (n := k)
  simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, sh_pow, Module.End.one_apply]
  simp only [cs, sh, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  simp only [Nat.cast_ofNat, mul_one, this]
  push_cast; ring

/-- A Fibonacci-sor legrövidebb szabálya valóban két irányú: a tétel feltételei nem üresek. -/
theorem fib_ket_irany : ∃ q, Legrovidebb Int.fib q ∧ q.natDegree = 2 := by
  have deg : (C (-1) * X + C (-1) : ℚ[X]).degree < 2 := lt_of_le_of_lt degree_linear_le (by norm_num)
  have c0 : (X ^ 2 - X - 1 : ℚ[X]) = X ^ 2 + (C (-1) * X + C (-1)) := by simp; ring
  have mo : (X ^ 2 - X - 1 : ℚ[X]).Monic := by rw [c0]; exact monic_X_pow_add (n := 2) deg
  have nd : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  obtain ⟨q, hq⟩ := van_legrovidebb mo.ne_zero fib_pelda
  refine ⟨q, hq, ?_⟩
  have le : q.natDegree ≤ 2 := nd ▸ natDegree_le_of_dvd (hq.oszt _ fib_pelda) mo.ne_zero
  have n1 : q.natDegree ≠ 1 := by
    intro h
    have := egy_irany hq h 2
    have h3 := Int.fib_add_two 1
    norm_num at h3 this
    rw [h3] at this; norm_num at this
  have n0 : q.natDegree ≠ 0 := by
    intro h
    have := congrFun hq.all 1
    rw [ap, h] at this
    have l : q.coeff 0 = 1 := by rw [← h]; exact hq.monic.coeff_natDegree
    simp [l, cs] at this
  omega

end NevTetel

#print axioms NevTetel.van_legrovidebb
#print axioms NevTetel.L1
#print axioms NevTetel.L2
#print axioms NevTetel.L3
#print axioms NevTetel.nev
#print axioms NevTetel.csak_fibonacci
#print axioms NevTetel.egy_irany
#print axioms NevTetel.invarians
#print axioms NevTetel.hosszabb
#print axioms NevTetel.relativitas
#print axioms NevTetel.fib_pelda
#print axioms NevTetel.fib_ket_irany
