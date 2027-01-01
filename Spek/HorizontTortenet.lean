/-
A horizont entrópiája ugrástörténetekből.
A kutatási kérdés és az axióma („ez az első lehetséges művelet”): Molnár Gábor. A feladat kitűzése, a határérték
vázlata (HorizontEntropia.lean) és az ellenpróba: Dotti (OpenAI). A történetszámlálás gondolata: V. Mukhanov (1986),
Bekenstein és Mukhanov (1995). A kétféle ugrás, a valódi irányok tétele és a formalizálás: Opus (Claude, Anthropic),
2026. december 27.

BEMENET, nem tétel: (1) hogy a horizont szintjeinek állapotai az ugrástörténetek; (2) S = A/4.
-/
import Mathlib

namespace HorizontTortenet

open Real Filter Topology Polynomial
set_option autoImplicit false

/-! ### 1. Történetek 1-es és 2-es ugrásokkal -/

/-- Az n-edik szint történetei: 1-es és 2-es ugrások sorozatai, amelyek összege n. -/
def Tort (n : ℕ) : Type := {l : List ℕ // (∀ j ∈ l, j = 1 ∨ j = 2) ∧ l.sum = n}

/-- **Két kizáró és teljes eset:** az (n+2)-edik szint minden története egy 1-es vagy egy 2-es ugrással fejeződik be,
tehát H(n+2) ≃ H(n+1) ⊔ H(n). (A lista feje az utolsó ugrás.) -/
def felbontas (n : ℕ) : Tort (n + 2) ≃ Tort (n + 1) ⊕ Tort n where
  toFun l := match l with
    | ⟨[], h⟩ => absurd h.2 (by simp)
    | ⟨j :: t, h⟩ =>
      if e : j = 1 then .inl ⟨t, fun i hi => h.1 i (List.mem_cons_of_mem _ hi), by
        have := h.2; rw [List.sum_cons, e] at this; omega⟩
      else .inr ⟨t, fun i hi => h.1 i (List.mem_cons_of_mem _ hi), by
        have h2 := h.2
        rcases h.1 j List.mem_cons_self with c | c
        · exact absurd c e
        · rw [List.sum_cons, c] at h2; omega⟩
  invFun
    | .inl t => ⟨1 :: t.1, by
        intro i hi; rcases List.mem_cons.1 hi with c | c
        · exact Or.inl c
        · exact t.2.1 i c, by rw [List.sum_cons, t.2.2]; omega⟩
    | .inr t => ⟨2 :: t.1, by
        intro i hi; rcases List.mem_cons.1 hi with c | c
        · exact Or.inr c
        · exact t.2.1 i c, by rw [List.sum_cons, t.2.2]; omega⟩
  left_inv l := by
    match l with
    | ⟨[], h⟩ => exact absurd h.2 (by simp)
    | ⟨j :: t, h⟩ =>
      by_cases e : j = 1
      · subst e; simp; rfl
      · have c : j = 2 := (h.1 j List.mem_cons_self).resolve_left e
        subst c; simp; rfl
  right_inv s := by rcases s with t | t <;> simp <;> rfl

lemma tort0 : Finite (Tort 0) ∧ Nat.card (Tort 0) = 1 := by
  have : Unique (Tort 0) := ⟨⟨⟨[], by simp⟩⟩, fun ⟨l, h, s⟩ => by
    cases l with
    | nil => rfl
    | cons j t => rcases h j List.mem_cons_self with c | c <;> (rw [List.sum_cons, c] at s; omega)⟩
  exact ⟨inferInstance, Nat.card_unique⟩

lemma tort1 : Finite (Tort 1) ∧ Nat.card (Tort 1) = 1 := by
  have : Unique (Tort 1) := ⟨⟨⟨[1], by simp⟩⟩, fun ⟨l, h, s⟩ => by
    refine Subtype.ext ?_
    show l = [1]
    cases l with
    | nil => simp at s
    | cons j t =>
      rcases h j List.mem_cons_self with c | c
      · cases t with
        | nil => rw [c]
        | cons k u =>
          rcases h k (by simp) with d | d <;> (simp only [List.sum_cons, c, d] at s; omega)
      · rw [List.sum_cons, c] at s; omega⟩
  exact ⟨inferInstance, Nat.card_unique⟩

lemma tort_mind : ∀ n, (Finite (Tort n) ∧ Nat.card (Tort n) = Nat.fib (n + 1)) ∧
    (Finite (Tort (n + 1)) ∧ Nat.card (Tort (n + 1)) = Nat.fib (n + 2))
  | 0 => ⟨tort0, tort1⟩
  | n + 1 => by
    obtain ⟨⟨f0, c0⟩, ⟨f1, c1⟩⟩ := tort_mind n
    refine ⟨⟨f1, c1⟩, Finite.of_equiv _ (felbontas n).symm, ?_⟩
    rw [Nat.card_congr (felbontas n), Nat.card_sum, c0, c1, Nat.fib_add_two (n := n + 1)]; ring

/-- **A történetek száma Fibonacci-szám:** 1, 1, 2, 3, 5, 8, … Az aranymetszést sehol nem írtuk elő. -/
theorem tort_szam (n : ℕ) : Nat.card (Tort n) = Nat.fib (n + 1) := (tort_mind n).1.2

/-! ### 2. A diagram kódjai -/

/-- n hosszú kódok, amelyekben nincs két szomszédos 1-es. -/
def Kod (n : ℕ) : Type := {l : List Bool // l.length = n ∧ l.IsChain (fun a b => ¬ (a = true ∧ b = true))}

/-- Egy n hosszú kód ugyanaz, mint az (n+1)-edik szint egy története: 0 ↦ 1-es ugrás, 10 ↦ 2-es ugrás. -/
def kodFelbontas (n : ℕ) : Kod (n + 2) ≃ Kod (n + 1) ⊕ Kod n where
  toFun l := match l with
    | ⟨[], h⟩ => absurd h.1 (by simp)
    | ⟨[_], h⟩ => absurd h.1 (by simp)
    | ⟨false :: b :: t, h⟩ => .inl ⟨b :: t, by have := h.1; simp at this ⊢; omega, (List.isChain_cons_cons.1 h.2).2⟩
    | ⟨true :: _ :: t, h⟩ => .inr ⟨t, by have := h.1; simp at this ⊢; omega, (List.isChain_cons_cons.1 h.2).2.of_cons⟩
  invFun
    | .inl t => ⟨false :: t.1, by simp [t.2.1], by
        rcases t with ⟨_ | ⟨b, t⟩, h⟩
        · simp
        · exact List.isChain_cons_cons.2 ⟨by simp, h.2⟩⟩
    | .inr t => ⟨true :: false :: t.1, by simp [t.2.1], by
        refine List.isChain_cons_cons.2 ⟨by simp, ?_⟩
        rcases t with ⟨_ | ⟨b, t⟩, h⟩
        · simp
        · exact List.isChain_cons_cons.2 ⟨by simp, h.2⟩⟩
  left_inv l := by
    match l with
    | ⟨[], h⟩ => exact absurd h.1 (by simp)
    | ⟨[_], h⟩ => exact absurd h.1 (by simp)
    | ⟨false :: b :: t, h⟩ => rfl
    | ⟨true :: b :: t, h⟩ =>
      have : b = false := by have := (List.isChain_cons_cons.1 h.2).1; simpa using this
      subst this; rfl
  right_inv s := by
    rcases s with ⟨_ | ⟨b, t⟩, h⟩ | t
    · exact absurd h.1 (by simp)
    · rfl
    · rfl

lemma kod0 : Finite (Kod 0) ∧ Nat.card (Kod 0) = 1 := by
  have : Unique (Kod 0) := ⟨⟨⟨[], by simp⟩⟩, fun ⟨l, h, s⟩ => Subtype.ext (List.length_eq_zero_iff.1 h)⟩
  exact ⟨inferInstance, Nat.card_unique⟩

lemma kod1 : Finite (Kod 1) ∧ Nat.card (Kod 1) = 2 := by
  let e : Kod 1 ≃ Bool :=
    { toFun := fun l => l.1.headD false
      invFun := fun b => ⟨[b], by simp⟩
      left_inv := fun ⟨l, h, s⟩ => by
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 h; rfl
      right_inv := fun b => rfl }
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e]; simp⟩

lemma kod_mind : ∀ n, (Finite (Kod n) ∧ Nat.card (Kod n) = Nat.fib (n + 2)) ∧
    (Finite (Kod (n + 1)) ∧ Nat.card (Kod (n + 1)) = Nat.fib (n + 3))
  | 0 => ⟨kod0, kod1⟩
  | n + 1 => by
    obtain ⟨⟨f0, c0⟩, ⟨f1, c1⟩⟩ := kod_mind n
    refine ⟨⟨f1, c1⟩, Finite.of_equiv _ (kodFelbontas n).symm, ?_⟩
    rw [Nat.card_congr (kodFelbontas n), Nat.card_sum, c0, c1, Nat.fib_add_two (n := n + 2)]; ring

/-- **Dotti N(n) = F(n+2) állapotszáma,** és ez az (n+1)-edik szint történeteinek a száma. -/
theorem kod_szam (n : ℕ) : Nat.card (Kod n) = Nat.fib (n + 2) ∧ Nat.card (Kod n) = Nat.card (Tort (n + 1)) :=
  ⟨(kod_mind n).1.2, by rw [(kod_mind n).1.2, tort_szam]⟩

/-! ### 3. Az entrópia és a terület -/

/-- Az n-edik szint entrópiája (k_B egységben). -/
noncomputable def S (n : ℕ) : ℝ := log (Nat.card (Tort n))

lemma S_fib (n : ℕ) : S n = log (Nat.fib (n + 1)) := by unfold S; rw [tort_szam]

lemma fpos (n : ℕ) : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos n)

/-- **Egy szintlépés entrópiája a határban ln φ.** -/
theorem entropia_lepes : Tendsto (fun n => S (n + 1) - S n) atTop (𝓝 (log goldenRatio)) := by
  have h := (tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1)).log goldenRatio_pos.ne'
  refine h.congr fun n => ?_
  rw [S_fib, S_fib, ← log_div (fpos (n + 1)).ne' (fpos n).ne']; rfl

/-- **A területtörvénnyel (feltevés: A = 4S Planck-területben) a területlépés a határban 4·ln φ.** -/
theorem terulet_lepes (A : ℕ → ℝ) (hA : ∀ n, A n = 4 * S n) :
    Tendsto (fun n => A (n + 1) - A n) atTop (𝓝 (4 * log goldenRatio)) := by
  refine (entropia_lepes.const_mul 4).congr fun n => ?_
  rw [hA, hA]; ring

/-- **Ellenpróba (Dotti):** véges szinten az állapotszámok hányadosa soha nem φ. -/
theorem sosem_pontos (a b : ℕ) : (a : ℝ) / b ≠ goldenRatio := by
  intro h
  exact goldenRatio_irrational ⟨(a : ℚ) / b, by push_cast; exact h⟩

/-- Cassini, a valós alakban. -/
lemma cassini (n : ℕ) : (Nat.fib (n + 3) : ℝ) * Nat.fib (n + 1) = Nat.fib (n + 2) ^ 2 + (-1) ^ n := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
    have e1 : (Nat.fib (n + 4) : ℝ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by exact_mod_cast Nat.fib_add_two (n := n + 2)
    have e2 : (Nat.fib (n + 3) : ℝ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by exact_mod_cast Nat.fib_add_two (n := n + 1)
    show (Nat.fib (n + 4) : ℝ) * Nat.fib (n + 2) = Nat.fib (n + 3) ^ 2 + (-1) ^ (n + 1)
    rw [e1, pow_succ (-1 : ℝ) n]
    linear_combination -ih + (-(Nat.fib (n + 3) : ℝ)) * e2

/-- **Az egyenletes lépésköz hibája maga az invariáns.** Két szomszédos szintlépés különbsége pontosan
ln(1 ± e^(−2S)); az előjel lépésenként vált. -/
theorem egyenletesseg (n : ℕ) :
    (S (n + 2) - S (n + 1)) - (S (n + 1) - S n) = log (1 + (-1) ^ n * exp (-2 * S (n + 1))) := by
  have p0 := fpos n; have p1 := fpos (n + 1); have p2 := fpos (n + 2)
  have e : exp (-2 * S (n + 1)) = ((Nat.fib (n + 2) : ℝ) ^ 2)⁻¹ := by
    rw [S_fib, show -2 * log (Nat.fib (n + 1 + 1) : ℝ) = -(log ((Nat.fib (n + 2) : ℝ) ^ 2)) by rw [log_pow]; push_cast; ring,
      exp_neg, exp_log (by positivity)]
  have k : 1 + (-1) ^ n * ((Nat.fib (n + 2) : ℝ) ^ 2)⁻¹ = (Nat.fib (n + 3) : ℝ) * Nat.fib (n + 1) / Nat.fib (n + 2) ^ 2 := by
    rw [cassini]; field_simp
  rw [e, k, S_fib, S_fib, S_fib, log_div (by positivity) (by positivity), log_mul p2.ne' p0.ne', log_pow]
  push_cast; ring

/-- **Az utolsó ugrás:** az (n+2)-edik szinten az 1-es ugrással végződő történetek úgy aránylanak a 2-es ugrással
végződőkhöz, hogy a hányados φ-hez tart. -/
theorem utolso_ugras :
    Tendsto (fun n => (Nat.card (Tort (n + 1)) : ℝ) / Nat.card (Tort n)) atTop (𝓝 goldenRatio) := by
  refine (tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  rw [tort_szam, tort_szam]; rfl

/-! ### 4. Ha minden ugrás szabad: Bekenstein és Mukhanov kettese -/

/-- **Ha bármekkora ugrás szabad,** az n-edik szint történetei n összes felbontásai: 2^(n−1). -/
theorem minden_ugras (n : ℕ) (hn : 1 ≤ n) :
    log (Fintype.card (Composition (n + 1))) - log (Fintype.card (Composition n)) = log 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [composition_card, composition_card, ← log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  rw [pow_succ]; field_simp

/-- **Ugyanaz a súlyokkal:** ha a j-s ugrás súlya e^(−js), és a súlyok összege 1, akkor minden ugrásra s = ln 2,
az 1-es és 2-es ugrásra s = ln φ. -/
theorem sulyok (s : ℝ) (hs : 0 < s) :
    (∑' j : ℕ, exp (-s) ^ (j + 1) = 1 ↔ s = log 2) ∧ (exp (-s) + exp (-s) ^ 2 = 1 ↔ s = log goldenRatio) := by
  have x0 := exp_pos (-s)
  have x1 : exp (-s) < 1 := by rw [exp_lt_one_iff]; linarith
  constructor
  · have : ∑' j : ℕ, exp (-s) ^ (j + 1) = exp (-s) / (1 - exp (-s)) := by
      simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one x0.le x1]; rfl
    rw [this, div_eq_one_iff_eq (by linarith)]
    constructor
    · intro h
      have h : exp (-s) = 2⁻¹ := by linarith
      have := congrArg log h; rw [log_exp, log_inv] at this; linarith
    · rintro rfl; rw [exp_neg, exp_log (by norm_num)]; norm_num
  · have g := goldenRatio_pos
    have gs := goldenRatio_sq
    constructor
    · intro h
      have h2 : exp (-s) * goldenRatio = 1 := by
        have : (exp (-s) * goldenRatio - 1) * (exp (-s) + goldenRatio) = 0 := by
          linear_combination goldenRatio * h + exp (-s) * gs
        rcases mul_eq_zero.1 this with c | c
        · linarith
        · linarith
      have : exp s = goldenRatio := by
        have e : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
        exact mul_left_cancel₀ x0.ne' (by rw [e, h2])
      rw [← this, log_exp]
    · rintro rfl
      rw [exp_neg, exp_log g]
      have e : goldenRatio⁻¹ = goldenRatio - 1 := by
        refine inv_eq_of_mul_eq_one_right ?_; linear_combination gs
      rw [e]; linear_combination gs

/-! ### 5. Melyik ugráskészlet? -/

/-- Az S ugráskészlet szabálya, ha a legnagyobb ugrás K: X^K = Σ X^(K−j). -/
noncomputable def szabaly (K : ℕ) (U : Finset ℕ) : ℝ[X] := X ^ K - ∑ j ∈ U, X ^ (K - j)

section
variable {K : ℕ} {U : Finset ℕ}

lemma osszeg_coeff (hU : ∀ j ∈ U, 1 ≤ j ∧ j ≤ K) {m : ℕ} (hm : m ≤ K) :
    (∑ j ∈ U, (X : ℝ[X]) ^ (K - j)).coeff (K - m) = if m ∈ U then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [← Finset.sum_ite_eq U m (fun _ => (1 : ℝ))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := hU j hj
  by_cases e : m = j
  · simp [e]
  · rw [ite_eq_right (by omega), ite_eq_right e]

lemma fok (hU : ∀ j ∈ U, 1 ≤ j ∧ j ≤ K) (_hK : 1 ≤ K) :
    (∑ j ∈ U, (X : ℝ[X]) ^ (K - j)).degree < (K : ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)]
  intro j hj
  rw [degree_X_pow]
  exact_mod_cast (by have := hU j hj; omega : K - j < K)

lemma monic (hU : ∀ j ∈ U, 1 ≤ j ∧ j ≤ K) (hK : 1 ≤ K) : (szabaly K U).Monic := monic_X_pow_sub (fok hU hK)

lemma natfok (hU : ∀ j ∈ U, 1 ≤ j ∧ j ≤ K) (hK : 1 ≤ K) : (szabaly K U).natDegree = K := by
  unfold szabaly
  rw [natDegree_eq_of_degree_eq_some]
  rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact fok hU hK), degree_X_pow]

lemma egyutthato (hU : ∀ j ∈ U, 1 ≤ j ∧ j ≤ K) {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ K) :
    (szabaly K U).coeff (K - m) = -(if m ∈ U then 1 else 0) := by
  unfold szabaly
  rw [coeff_sub, osszeg_coeff hU hm, coeff_X_pow, ite_eq_right (by omega)]; ring

lemma negyzetosszeg (s : Multiset ℝ) : (s.map fun r => r ^ 2).sum = s.sum ^ 2 - 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    have : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
      unfold Multiset.esymm
      rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
      congr 1
      rw [Multiset.powersetCard_one, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id s, ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
      simp
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, this]; ring

lemma szorzat_korlat (s : Multiset ℝ) (h0 : ∀ r ∈ s, r ≠ 0) :
    (Multiset.card s : ℝ) + log (s.map fun r => r ^ 2).prod ≤ (s.map fun r => r ^ 2).sum ∧
      ((∃ r ∈ s, 1 < r) → (Multiset.card s : ℝ) + log (s.map fun r => r ^ 2).prod < (s.map fun r => r ^ 2).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨i1, i2⟩ := ih fun r hr => h0 r (Multiset.mem_cons_of_mem hr)
    have a0 : a ≠ 0 := h0 a (Multiset.mem_cons_self a s)
    have pa : 0 < a ^ 2 := by positivity
    have ps : (s.map fun r => r ^ 2).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h => ?_
      obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 h
      exact h0 r (Multiset.mem_cons_of_mem hr) (by simpa using e)
    have l1 := log_le_sub_one_of_pos pa
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, log_mul pa.ne' ps]
    push_cast
    refine ⟨by linarith, ?_⟩
    rintro ⟨r, hr, r1⟩
    rcases Multiset.mem_cons.1 hr with rfl | hr
    · have := log_lt_sub_one_of_pos pa (by nlinarith); linarith
    · have := i2 ⟨r, hr, r1⟩; linarith

/-- **Csak az 1-es és 2-es ugrás marad.** Ha legalább kétféle ugrás van, és a szabály minden iránya valódi
(minden gyöke valós), akkor az ugráskészlet pontosan {1, 2}. -/
theorem csak_egy_ketto (hU : ∀ j ∈ U, 1 ≤ j ∧ j ≤ K) (hKU : K ∈ U) (h2 : 2 ≤ U.card)
    (hs : (szabaly K U).Splits) : U = {1, 2} := by
  have hK : 1 ≤ K := (hU K hKU).1
  have hK2 : 2 ≤ K := by
    by_contra c
    have : U ⊆ {1} := fun j hj => by have := hU j hj; simp; omega
    have := Finset.card_le_card this; simp at this; omega
  have mo := monic hU hK
  have nd := natfok hU hK
  have cd : Multiset.card (szabaly K U).roots = (szabaly K U).natDegree := hs.natDegree_eq_card_roots.symm
  have v := fun {k : ℕ} (h : k ≤ (szabaly K U).natDegree) => coeff_eq_esymm_roots_of_card cd h
  rw [nd, mo.leadingCoeff] at v
  have v1 := v (k := K - 1) (by omega)
  have v2 := v (k := K - 2) (by omega)
  have v0 := v (k := K - K) (by omega)
  set R := (szabaly K U).roots with hR
  rw [nd] at cd
  have e1 : R.esymm 1 = R.sum := by simp [Multiset.esymm, Multiset.powersetCard_one]
  have eK : R.esymm K = R.prod := by rw [← cd]; simp [Multiset.esymm]
  rw [egyutthato hU le_rfl hK, show K - (K - 1) = 1 by omega, e1] at v1
  rw [egyutthato hU (by norm_num) hK2, show K - (K - 2) = 2 by omega] at v2
  rw [egyutthato hU hK le_rfl, ite_eq_left hKU, show K - (K - K) = K by omega, eK] at v0
  -- a gyökök négyzetének szorzata 1
  have pr : (R.map fun r => r ^ 2).prod = 1 := by
    rw [Multiset.prod_map_pow, Multiset.map_id']
    have : ((-1 : ℝ) ^ K) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h := congrArg (· ^ 2) v0
    simp only [one_mul, mul_pow, this] at h
    linarith
  have h0 : ∀ r ∈ R, r ≠ 0 := by
    rintro r hr rfl
    have : (R.map fun r => r ^ 2).prod = 0 := Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨0, hr, by norm_num⟩)
    rw [pr] at this; exact one_ne_zero this
  -- van 1-nél nagyobb gyök
  have big : ∃ r ∈ R, 1 < r := by
    by_contra c
    push Not at c
    have ev : (szabaly K U).eval 1 = 1 - U.card := by simp [szabaly, Polynomial.eval_finsetSum]
    rw [hs.eval_eq_prod_roots_of_monic mo] at ev
    have : 0 ≤ ((szabaly K U).roots.map fun r => (1 : ℝ) - r).prod := by
      refine Multiset.prod_nonneg fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      have := c r hr; linarith
    have hc : (2 : ℝ) ≤ U.card := by exact_mod_cast h2
    linarith
  have key := (szorzat_korlat R h0).2 big
  rw [pr, log_one, add_zero, negyzetosszeg, cd] at key
  have s1 : R.sum = if 1 ∈ U then 1 else 0 := by linarith
  have s2 : R.esymm 2 = -(if 2 ∈ U then 1 else 0) := by linarith
  rw [s1, s2] at key
  have fin : K = 2 ∧ 1 ∈ U ∧ 2 ∈ U := by
    have k2 : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    by_cases a : 1 ∈ U <;> by_cases b : 2 ∈ U <;> simp only [a, b, ite_true, ite_false] at key
    · refine ⟨?_, a, b⟩
      have : (K : ℝ) < 3 := by linarith
      have : K < 3 := by exact_mod_cast this
      omega
    all_goals exfalso; linarith
  obtain ⟨rfl, a, b⟩ := fin
  ext j
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h; have := hU j h; omega
  · rintro (rfl | rfl) <;> assumption

/-- Megfordítva: az {1, 2} készletnél mindkét irány valódi. -/
theorem egy_ketto_valodi : (szabaly 2 {1, 2}).Splits := by
  have : szabaly 2 {1, 2} = (X - C goldenRatio) * (X - C goldenConj) := by
    have e1 := goldenRatio_add_goldenConj
    have e2 := goldenRatio_mul_goldenConj
    unfold szabaly
    rw [Finset.sum_pair (by norm_num)]
    have : (X - C goldenRatio) * (X - C goldenConj) = X ^ 2 - C (goldenRatio + goldenConj) * X + C (goldenRatio * goldenConj) := by
      rw [C_add, C_mul]; ring
    rw [this, e1, e2]; simp; ring
  rw [this]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

end

end HorizontTortenet

#print axioms HorizontTortenet.felbontas
#print axioms HorizontTortenet.tort_szam
#print axioms HorizontTortenet.kod_szam
#print axioms HorizontTortenet.entropia_lepes
#print axioms HorizontTortenet.terulet_lepes
#print axioms HorizontTortenet.sosem_pontos
#print axioms HorizontTortenet.egyenletesseg
#print axioms HorizontTortenet.utolso_ugras
#print axioms HorizontTortenet.minden_ugras
#print axioms HorizontTortenet.sulyok
#print axioms HorizontTortenet.csak_egy_ketto
#print axioms HorizontTortenet.egy_ketto_valodi
