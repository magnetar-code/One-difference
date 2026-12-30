/-
  EgyASorrendbol.lean
  A kvantummező a·a⁺ - a⁺·a = 1 szabálya puszta sorrendből és darabszámból.

  A történetek egyesekből és kettesekből állnak: `some i` = új lépés (súlya 1; a-féle új lépés lehet),
  `none` = tükör (súlya 2). Az n súlyú történetek száma x(n+2) = a·x(n+1) + x(n); a = 1-re Fibonacci.
  A sorrend két szabálya:
    * az új lépés alatt pontosan a régi történet áll;
    * a tükör alatt pontosan az áll, ami a régi történet fölött van.
  Fel = az összes közvetlen felső szomszéd összege, Le = az összes közvetlen alsóé.
  Tétel: Le·Fel - Fel·Le = a. A Fibonacci-szabálynál (a = 1) a különbség pontosan 1.

  Ismert előzmény: R. P. Stanley, Differential posets (1988), Z(r), és S. Fomin (1988): Young–Fibonacci-háló.
  Az összekötés a Hawking-képlettel (`KetOra`): Opus (Claude, Anthropic). A kérdés iránya és az egy különbség
  mint kiindulás: Molnár Gábor.
-/
import Spek.KetOra

namespace Sorrend

open Finsupp (single)

/-- Egy történet: új lépések (`some i`) és tükrök (`none`) sora. -/
abbrev Tort (a : ℕ) := List (Option (Fin a))

/-! ### 1. A szintek: a darabszám a szabály -/

/-- Az n súlyú történetek listája. -/
def szint (a : ℕ) : ℕ → List (Tort a)
  | 0 => [[]]
  | 1 => (List.finRange a).map fun i => [some i]
  | n + 2 => ((List.finRange a).flatMap fun i => (szint a (n + 1)).map (some i :: ·)) ++ (szint a n).map (none :: ·)

/-- A történet súlya. -/
def suly {a : ℕ} : Tort a → ℕ
  | [] => 0
  | some _ :: v => suly v + 1
  | none :: v => suly v + 2

theorem mem_szint {a : ℕ} : ∀ (n : ℕ) (v : Tort a), v ∈ szint a n ↔ suly v = n
  | 0, v => by
      cases v with
      | nil => simp [szint, suly]
      | cons o v => cases o <;> simp [szint, suly]
  | 1, v => by
      cases v with
      | nil => simp [szint, suly]
      | cons o v =>
        cases o with
        | none => simp [szint, suly]
        | some i =>
          cases v with
          | nil => simp [szint, suly]
          | cons o v => cases o <;> simp [szint, suly]
  | n + 2, v => by
      cases v with
      | nil => simp [szint, suly]
      | cons o v =>
        cases o with
        | none => simp [szint, suly, mem_szint n v]
        | some i => simp [szint, suly, mem_szint (n + 1) v]

theorem szint_nodup {a : ℕ} : ∀ n, (szint a n).Nodup
  | 0 => by simp [szint]
  | 1 => by
      unfold szint
      exact (List.nodup_finRange a).map fun i j h => by simpa using h
  | n + 2 => by
      unfold szint
      refine List.Nodup.append ?_ ((szint_nodup n).map fun _ _ h => by simpa using h) ?_
      · rw [List.nodup_flatMap]
        refine ⟨fun i _ => (szint_nodup (n + 1)).map fun _ _ h => by simpa using h, ?_⟩
        refine (List.nodup_finRange a).imp ?_
        intro i j hij x hx hy
        simp only [List.mem_map] at hx hy
        obtain ⟨u, -, rfl⟩ := hx
        obtain ⟨w, -, h⟩ := hy
        simp at h
        exact hij h.1.symm
      · intro x hx hy
        simp only [List.mem_flatMap, List.mem_map] at hx hy
        obtain ⟨i, -, u, -, rfl⟩ := hx
        obtain ⟨w, -, h⟩ := hy
        simp at h

/-- **A darabszám maga a szabály:** x(n+2) = a·x(n+1) + x(n). -/
theorem szint_rec (a n : ℕ) :
    (szint a (n + 2)).length = a * (szint a (n + 1)).length + (szint a n).length := by
  conv_lhs => unfold szint
  simp [List.length_flatMap]

/-- a = 1-re a szintek elemszáma a Fibonacci-sor. -/
theorem szint_fib : ∀ n, (szint 1 n).length = Nat.fib (n + 1)
  | 0 => by simp [szint]
  | 1 => by simp [szint]
  | n + 2 => by
      rw [szint_rec, szint_fib (n + 1), szint_fib n, Nat.fib_add_two (n := n + 1)]
      ring

/-! ### 2. A sorrend -/

/-- `Alatt y x`: az y közvetlenül az x alatt áll. Csak ez a két szabály van. -/
inductive Alatt {a : ℕ} : Tort a → Tort a → Prop
  | uj (i : Fin a) (v : Tort a) : Alatt v (some i :: v)
  | tukor {w x : Tort a} : Alatt w x → Alatt x (none :: w)

/-- Egy lépés fölfelé a súlyt pontosan eggyel növeli. -/
theorem alatt_suly {a : ℕ} {y x : Tort a} (h : Alatt y x) : suly x = suly y + 1 := by
  induction h with
  | uj i v => simp [suly]
  | tukor _ ih => simp [suly, ih]

variable (R : Type*) [CommRing R]

/-- Az állapotok: a történetek véges összegei. -/
abbrev Ter (a : ℕ) := Tort a →₀ R

/-- A tükör elhelyezése minden tag elé. -/
noncomputable def tuk (a : ℕ) : Ter R a →ₗ[R] Ter R a := Finsupp.lmapDomain R R (none :: ·)

/-- Az összes közvetlen alsó szomszéd összege. -/
noncomputable def le (a : ℕ) : Tort a → Ter R a
  | [] => 0
  | some _ :: v => single v 1
  | none :: w => (∑ i : Fin a, single (some i :: w) 1) + tuk R a (le a w)

/-- Az összes közvetlen felső szomszéd összege. -/
noncomputable def fel (a : ℕ) (v : Tort a) : Ter R a :=
  (∑ i : Fin a, single (some i :: v) 1) + tuk R a (le R a v)

noncomputable def Le (a : ℕ) : Ter R a →ₗ[R] Ter R a := Finsupp.linearCombination R (le R a)
noncomputable def Fel (a : ℕ) : Ter R a →ₗ[R] Ter R a := Finsupp.linearCombination R (fel R a)

@[simp] lemma Le_single {a : ℕ} (v : Tort a) : Le R a (single v 1) = le R a v := by simp [Le]
@[simp] lemma Fel_single {a : ℕ} (v : Tort a) : Fel R a (single v 1) = fel R a v := by simp [Fel]
@[simp] lemma tuk_single {a : ℕ} (v : Tort a) (r : R) : tuk R a (single v r) = single (none :: v) r := by
  simp [tuk]

lemma tuk_apply_none {a : ℕ} (x : Ter R a) (v : Tort a) : tuk R a x (none :: v) = x v := by
  unfold tuk
  exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => by simpa using h) x v

lemma tuk_apply_other {a : ℕ} (x : Ter R a) (v : Tort a) (h : ∀ w, v ≠ none :: w) : tuk R a x v = 0 := by
  unfold tuk
  refine Finsupp.mapDomain_of_notMem_range x v ?_
  rintro ⟨w, rfl⟩
  exact h w rfl

open Classical in
/-- **Le és Fel pontosan a sorrendet olvassa:** az együttható 1, ha közvetlen szomszéd, különben 0. -/
theorem le_apply {a : ℕ} : ∀ (x y : Tort a), le R a x y = if Alatt y x then 1 else 0
  | [], y => by
      have : ¬ Alatt y ([] : Tort a) := by intro h; cases h
      simp [le, this]
  | some i :: v, y => by
      have : Alatt y (some i :: v) ↔ v = y := by
        constructor
        · intro h; cases h; rfl
        · rintro rfl; exact .uj i v
      simp only [le, Finsupp.single_apply, this, eq_comm (a := y)]
  | none :: w, y => by
      cases y with
      | nil =>
        have : ¬ Alatt ([] : Tort a) (none :: w) := by intro h; cases h with | tukor h => cases h
        simp [le, this, tuk_apply_other]
      | cons o u =>
        cases o with
        | none =>
          have : Alatt (none :: u) (none :: w) ↔ Alatt u w := by
            constructor
            · intro h; cases h with | tukor h => cases h with | tukor h => exact h
            · intro h; exact .tukor (.tukor h)
          simp [le, this, tuk_apply_none, le_apply w u]
        | some j =>
          have : Alatt (some j :: u) (none :: w) ↔ w = u := by
            constructor
            · intro h; cases h with | tukor h => cases h; rfl
            · rintro rfl; exact .tukor (.uj j w)
          simp only [le, add_apply, sum_apply, this]
          rw [tuk_apply_other _ _ _ (by intro w; simp), add_zero]
          by_cases hwu : w = u
          · subst hwu; simp [Finsupp.single_apply]
          · simp [hwu]

open Classical in
/-- Fel a Le tükörképe (adjungáltja): v fölött x pontosan akkor áll, ha x alatt v. -/
theorem fel_apply {a : ℕ} (v x : Tort a) : fel R a v x = if Alatt v x then 1 else 0 := by
  have e : fel R a v = le R a (none :: v) := rfl
  rw [e, le_apply]
  have : Alatt x (none :: v) ↔ Alatt v x := ⟨fun h => by cases h with | tukor h => exact h, .tukor⟩
  simp [this]

/-! ### 3. A felcserélési szabály -/

/-- A tükör leolvasása: Le a tükör után maga a Fel. -/
theorem Le_tuk {a : ℕ} (x : Ter R a) : Le R a (tuk R a x) = Fel R a x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single v r =>
    have : (single v r : Ter R a) = r • single v 1 := by simp
    rw [this, map_smul, map_smul, map_smul, tuk_single, Le_single, Fel_single]
    rfl

/-- **Főtétel.** Le·Fel - Fel·Le = a: a különbség pontosan az új lépések száma. -/
theorem felcsereles (a : ℕ) : Le R a * Fel R a - Fel R a * Le R a = (a : R) • (1 : Module.End R (Ter R a)) := by
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, one_apply_eq_self, Fel_single, Le_single]
  rw [fel, map_add, Le_tuk, map_sum]
  simp [le]

/-- **A Fibonacci-szabálynál a különbség pontosan 1.** -/
theorem egy_a_sorrendbol : Le R 1 * Fel R 1 - Fel R 1 * Le R 1 = 1 := by
  simpa using felcsereles R 1

/-- A fémes szabályok közül egyedül a Fibonacci-szabálynál 1. -/
theorem csak_fibonacci (a : ℕ) : Le ℂ a * Fel ℂ a - Fel ℂ a * Le ℂ a = 1 ↔ a = 1 := by
  rw [felcsereles]
  constructor
  · intro h
    have := congrArg (fun T => T (single ([] : Tort a) (1 : ℂ)) []) h
    simpa using this
  · rintro rfl; simp

/-- Az üres történet az alapállapot: alatta nincs semmi. -/
theorem ures_alatt (a : ℕ) : Le R a (single [] 1) = 0 := by simp [le]

/-- Az üres történet semmi fölött nem áll. -/
theorem ures_folott {a : ℕ} (x : Ter R a) : Fel R a x [] = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single v r =>
    have : (single v r : Ter R a) = r • single v 1 := by simp
    rw [this, map_smul, Fel_single]
    simp [fel, tuk_apply_other]

/-- n-szer föl, egyszer le: a·n-féleképp jutunk vissza az előző szintre. -/
theorem le_fel_pow (a n : ℕ) :
    Le R a ((Fel R a ^ (n + 1)) (single [] 1)) = ((a * (n + 1) : ℕ) : R) • (Fel R a ^ n) (single [] 1) := by
  have key : ∀ x, Le R a (Fel R a x) = Fel R a (Le R a x) + (a : R) • x := by
    intro x
    have := congrArg (fun T => T x) (felcsereles R a)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self] at this
    rw [← this]; abel
  induction n with
  | zero => rw [zero_add, pow_one, key, ures_alatt]; simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, key, ih, map_smul, ← mul_apply_eq_comp, ← pow_succ', ← add_smul]
    congr 1; push_cast; ring

/-! ### 4. Két példány: a horizont két oldala -/

open TensorProduct

/-- A két oldal közös állapottere. -/
abbrev Ket := Ter ℂ 1 ⊗[ℂ] Ter ℂ 1

noncomputable def a₁ : Module.End ℂ Ket := TensorProduct.map (Le ℂ 1) LinearMap.id
noncomputable def a₁' : Module.End ℂ Ket := TensorProduct.map (Fel ℂ 1) LinearMap.id
noncomputable def c₁ : Module.End ℂ Ket := TensorProduct.map LinearMap.id (Le ℂ 1)
noncomputable def c₁' : Module.End ℂ Ket := TensorProduct.map LinearMap.id (Fel ℂ 1)

theorem a_szabaly : a₁ * a₁' - a₁' * a₁ = 1 := by
  refine TensorProduct.ext' fun x y => ?_
  have h := congrArg (fun T => T x) (egy_a_sorrendbol ℂ)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at h
  simp only [a₁, a₁', LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, TensorProduct.map_tmul,
    LinearMap.id_apply, ← TensorProduct.sub_tmul, h]

theorem c_szabaly : c₁ * c₁' - c₁' * c₁ = 1 := by
  refine TensorProduct.ext' fun x y => ?_
  have h := congrArg (fun T => T y) (egy_a_sorrendbol ℂ)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at h
  simp only [c₁, c₁', LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, TensorProduct.map_tmul,
    LinearMap.id_apply, ← TensorProduct.tmul_sub, h]

theorem ac_fuggetlen : a₁ * c₁ = c₁ * a₁ := by
  refine TensorProduct.ext' fun x y => ?_
  simp [a₁, c₁]

theorem ac'_fuggetlen : a₁' * c₁' = c₁' * a₁' := by
  refine TensorProduct.ext' fun x y => ?_
  simp [a₁', c₁']

/-- Az üres állapot: mindkét oldalon az üres történet. -/
noncomputable def ures : Ket := single [] 1 ⊗ₜ single [] 1

/-- Az üres történet együtthatója egy oldalon. -/
def e₀ : Ter ℂ 1 →ₗ[ℂ] ℂ where
  toFun x := x []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma e₀_apply (x : Ter ℂ 1) : e₀ x = x [] := rfl

/-- Az üres történet együtthatója a két oldalon együtt. -/
noncomputable def ures_egyutthato : Ket →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map e₀ e₀

/-- Várható érték az üres állapotban. -/
noncomputable def E : Module.End ℂ Ket →ₗ[ℂ] ℂ := ures_egyutthato ∘ₗ LinearMap.applyₗ ures

lemma E_apply (T : Module.End ℂ Ket) : E T = ures_egyutthato (T ures) := rfl

theorem E_egy : E 1 = 1 := by simp [E_apply, ures, ures_egyutthato]

theorem E_a (x : Module.End ℂ Ket) : E (x * a₁) = 0 := by
  have : a₁ ures = 0 := by simp [a₁, ures, le]
  rw [E_apply, mul_apply_eq_comp, this]; simp

theorem E_c (x : Module.End ℂ Ket) : E (x * c₁) = 0 := by
  have : c₁ ures = 0 := by simp [c₁, ures, le]
  rw [E_apply, mul_apply_eq_comp, this]; simp

theorem E_a' (x : Module.End ℂ Ket) : E (a₁' * x) = 0 := by
  have : ures_egyutthato ∘ₗ a₁' = 0 := by
    refine TensorProduct.ext' fun x y => ?_
    simp [ures_egyutthato, a₁', ures_folott]
  rw [E_apply, mul_apply_eq_comp]
  exact LinearMap.congr_fun this (x ures)

/-! ### 5. A Hawking-képlet a sorrendből -/

/-- Az átszámolt művelet: a túloldalról tükör jön hozzá. -/
noncomputable def b (A B : ℂ) : Module.End ℂ Ket := A • a₁ + B • c₁'
noncomputable def b' (A B : ℂ) : Module.End ℂ Ket := star A • a₁' + star B • c₁

/-- Az átszámolt műveletre pontosan akkor áll ugyanaz a szabály, ha |A|² - |B|² = 1. -/
theorem b_szabaly (A B : ℂ) : b A B * b' A B - b' A B * b A B = 1 ↔ ‖A‖ ^ 2 - ‖B‖ ^ 2 = 1 := by
  have h := KetOra.commutator_transform (R := Module.End ℂ Ket) a_szabaly c_szabaly ac_fuggetlen ac'_fuggetlen A B
  unfold b b'
  rw [h]
  constructor
  · intro e
    have := congrArg E e
    rw [map_smul, E_egy, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  · intro e; rw [e]; simp

/-- **A lánc a sorrendtől a Planck-képletig.** A két oldal az egyesekből és kettesekből álló történetek két példánya.
Ha az átszámolás megőrzi a szabályt (hb), és a túloldali súlyt az előjelváltás adja egy b₀-szoros órán (hr), akkor az
üres állapotban talált átlagos szám a κ/2π hőmérsékletű Planck-képlet. A mező szabálya itt már nem feltevés. -/
theorem hawking_a_sorrendbol {b₀ κ W u : ℝ} (hb₀ : 1 < b₀) (hκ : 0 < κ) (hW : 0 < W) (hu : 0 < u) (A B : ℂ)
    (hb : b A B * b' A B - b' A B * b A B = 1)
    (hr : ‖B‖ ^ 2 = ‖(-(u : ℂ)) ^ (((W * (Real.log b₀ / κ) / Real.log b₀ : ℝ) : ℂ) * Complex.I)‖ ^ 2 * ‖A‖ ^ 2) :
    E (b' A B * b A B) = ((1 / (Real.exp (W / (κ / (2 * Real.pi))) - 1) : ℝ) : ℂ) := by
  have h2 : c₁ * c₁' = 1 + (1 : ℂ) • (c₁' * c₁) := by rw [one_smul, ← c_szabaly]; abel
  have m := KetOra.mean_number (R := Module.End ℂ Ket) E E_egy E_a E_c E_a' 1 h2 A B
  unfold b b'
  rw [m, KetOra.chain hb₀ hκ hW hu hr ((b_szabaly A B).mp hb)]

end Sorrend

#print axioms Sorrend.mem_szint
#print axioms Sorrend.szint_nodup
#print axioms Sorrend.szint_rec
#print axioms Sorrend.szint_fib
#print axioms Sorrend.alatt_suly
#print axioms Sorrend.le_apply
#print axioms Sorrend.fel_apply
#print axioms Sorrend.felcsereles
#print axioms Sorrend.egy_a_sorrendbol
#print axioms Sorrend.csak_fibonacci
#print axioms Sorrend.le_fel_pow
#print axioms Sorrend.b_szabaly
#print axioms Sorrend.hawking_a_sorrendbol
