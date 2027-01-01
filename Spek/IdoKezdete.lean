/-
Mikor kezdődik az idő? Az idő a különbség különbségével kezdődik.
Kérdés és gondolat: Molnár Gábor. Formalizálás: Opus (Anthropic), 2026. december 26.

q : a pillérek növekvő sora (q 0 = 1). A kimaradó számok számlálója, H, az idő.
S i = q (i+1) - q i a különbség (a lépés), D k = S (k+1) - S k a különbség különbsége.
-/
import Spek.PillerOra

namespace IdoKezdete
open Finset

/-- A kimaradó számok száma 1-től v-ig. -/
noncomputable def H (q : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical exact ((Icc 1 v).filter (fun n => ¬ ∃ j, q j = n)).card

/-- A különbség: két szomszédos pillér távolsága. -/
def S (q : ℕ → ℕ) (i : ℕ) : ℤ := (q (i + 1) : ℤ) - q i
/-- A különbség különbsége. -/
def D (q : ℕ → ℕ) (k : ℕ) : ℤ := S q (k + 1) - S q k

variable {q : ℕ → ℕ}

lemma ge_one (hq : StrictMono q) (h0 : q 0 = 1) (j : ℕ) : 1 ≤ q j := by
  have := hq.monotone (Nat.zero_le j); omega

/-- A j-edik pillérnél az idő: a hely mínusz a pillérek száma. -/
theorem H_at (hq : StrictMono q) (h0 : q 0 = 1) (j : ℕ) : H q (q j) + (j + 1) = q j := by
  classical
  have e : (Icc 1 (q j)).filter (fun n => ∃ i, q i = n) = (range (j + 1)).image q := by
    ext n; simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, i, rfl⟩
      exact ⟨i, by have := hq.le_iff_le.1 h2; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨ge_one hq h0 i, hq.le_iff_le.2 (by omega)⟩, i, rfl⟩
  have c : ((Icc 1 (q j)).filter (fun n => ∃ i, q i = n)).card = j + 1 := by
    rw [e, card_image_of_injective _ hq.injective, card_range]
  have t := card_filter_add_card_filter_not (s := Icc 1 (q j)) (fun n => ∃ i, q i = n)
  rw [c, Nat.card_Icc] at t
  have hH : H q (q j) = ((Icc 1 (q j)).filter (fun n => ¬ ∃ i, q i = n)).card := by
    unfold H; congr
  omega

lemma H_mono (q : ℕ → ℕ) : Monotone (H q) := by
  classical
  intro a b h
  unfold H
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

lemma S_eq_sum (q : ℕ → ℕ) (i : ℕ) : S q i = S q 0 + ∑ k ∈ range i, D q k := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ← add_assoc, ← ih, D]; ring

/-- **Az idő a különbség különbségeinek kettős összege.** -/
theorem time_is_double_sum (hq : StrictMono q) (h0 : q 0 = 1) (h1 : q 1 = 2) (j : ℕ) :
    (H q (q j) : ℤ) = ∑ i ∈ range j, ∑ k ∈ range i, D q k := by
  have s0 : S q 0 = 1 := by simp [S, h0, h1]
  have key : ∀ j, (q j : ℤ) = 1 + j + ∑ i ∈ range j, ∑ k ∈ range i, D q k := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [sum_range_succ]
      have := S_eq_sum q j
      rw [s0] at this
      have hs : (q (j + 1) : ℤ) = q j + S q j := by simp [S]
      rw [hs, ih, this]; push_cast; ring
  have a := H_at hq h0 j
  have b := key j
  have a' : (H q (q j) : ℤ) + (j + 1) = q j := by exact_mod_cast a
  linarith

/-- **Az idő kezdete.** Ha J az első hely, ahol a különbség már nem 1, akkor a J-edik pillérig
nincs idő, és közvetlenül utána, a `q J + 1` számnál van az első ketyegés. -/
theorem first_tick (hq : StrictMono q) (h0 : q 0 = 1) (J : ℕ)
    (hsame : ∀ i < J, S q i = 1) (hnew : S q J ≠ 1) :
    (∀ v ≤ q J, H q v = 0) ∧ H q (q J + 1) = 1 := by
  classical
  have hv : ∀ i ≤ J, q i = i + 1 := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b := hsame i (by omega)
      simp only [S] at b; omega
  have hz : H q (q J) = 0 := by have := H_at hq h0 J; have := hv J le_rfl; omega
  refine ⟨fun v h => by have := H_mono q h; omega, ?_⟩
  have hgap : q J + 1 < q (J + 1) := by
    have a : q J < q (J + 1) := hq (Nat.lt_succ_self J)
    simp only [S] at hnew; omega
  have hn : ¬ ∃ j, q j = q J + 1 := by
    rintro ⟨j, hj⟩
    have a : J < j := hq.lt_iff_lt.1 (by omega)
    have b := hq.monotone (show J + 1 ≤ j from a)
    omega
  have hz' : ((Icc 1 (q J)).filter (fun n => ¬ ∃ j, q j = n)).card = 0 := by
    have : H q (q J) = ((Icc 1 (q J)).filter (fun n => ¬ ∃ j, q j = n)).card := by
      unfold H; congr
    omega
  have hs : H q (q J + 1) = ((Icc 1 (q J + 1)).filter (fun n => ¬ ∃ j, q j = n)).card := by
    unfold H; congr
  have hI : Icc 1 (q J + 1) = insert (q J + 1) (Icc 1 (q J)) := by
    ext n; simp only [mem_Icc, mem_insert]; omega
  rw [hs, hI, filter_insert, ite_eq_left hn, card_insert_of_notMem (by simp), hz']

/-- **Ha mindig ugyanaz a különbség ismétlődik, soha nincs idő; és csak akkor nincs.** -/
theorem no_time_iff (hq : StrictMono q) (h0 : q 0 = 1) (h1 : q 1 = 2) :
    (∀ v, H q v = 0) ↔ ∀ k, D q k = 0 := by
  have s0 : S q 0 = 1 := by simp [S, h0, h1]
  constructor
  · intro h
    have hS : ∀ i, S q i = 1 := by
      by_contra hc
      rw [not_forall] at hc
      classical
      have a := (first_tick hq h0 (Nat.find hc)
        (fun i hi => by_contra fun hh => Nat.find_min hc hi hh) (Nat.find_spec hc)).2
      rw [h] at a; omega
    intro k; simp [D, hS]
  · intro h v
    have a := time_is_double_sum hq h0 h1 v
    simp only [h, sum_const_zero, Nat.cast_eq_zero] at a
    have b := H_mono q (hq.id_le v)
    simp only [id] at b; omega

/-! ### A Molnár-diagram -/

/-- A diagram összes pillére sorban: 1, 2, 3, 4, 5, 6, 8, 10, 13, … -/
def pill (j : ℕ) : ℕ := if j < 2 then j + 1 else PillerOra.p (j - 2)

lemma pill_add (j : ℕ) : pill (j + 2) = PillerOra.p j := by simp [pill]

lemma pill_strictMono : StrictMono pill := by
  apply strictMono_nat_of_lt_succ
  intro j
  match j with
  | 0 => decide
  | 1 => decide
  | (j + 2) => rw [pill_add, show j + 2 + 1 = (j + 1) + 2 by ring, pill_add]; exact PillerOra.p_lt j

/-- Valóban pontosan az F és a 2F számok. -/
theorem pill_iff (v : ℕ) (hv : 1 ≤ v) :
    (∃ j, pill j = v) ↔ (∃ n, Nat.fib n = v) ∨ (∃ n, 2 * Nat.fib n = v) := by
  rcases Nat.lt_or_ge v 3 with h | h
  · interval_cases v
    · exact ⟨fun _ => Or.inl ⟨1, by decide⟩, fun _ => ⟨0, by decide⟩⟩
    · exact ⟨fun _ => Or.inl ⟨3, by decide⟩, fun _ => ⟨1, by decide⟩⟩
  · rw [← PillerOra.mem_iff v h]
    constructor
    · rintro ⟨j, hj⟩
      match j with
      | 0 => simp [pill] at hj; omega
      | 1 => simp [pill] at hj; omega
      | (j + 2) => exact ⟨j, by rw [← pill_add]; exact hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j + 2, by rw [pill_add]; exact hj⟩

/-- **A diagramon az idő a hetesnél kezdődik**: 6-ig a különbség mindig 1; ott lesz először más
(2), és a 7 az első ketyegés. -/
theorem diagram_first_tick :
    (∀ i < 5, S pill i = 1) ∧ S pill 5 = 2 ∧ (∀ v ≤ 6, H pill v = 0) ∧ H pill 7 = 1 := by
  have a : ∀ i < 5, S pill i = 1 := by
    intro i hi; interval_cases i <;> decide
  have b : S pill 5 = 2 := by decide
  have c := first_tick pill_strictMono (by decide) 5 a (by rw [b]; decide)
  have e : pill 5 = 6 := by decide
  rw [e] at c
  exact ⟨a, b, c.1, c.2⟩

/-- A diagramon az idő minden pillérnél a különbség különbségeinek kettős összege. -/
theorem diagram_time (j : ℕ) :
    (H pill (pill j) : ℤ) = ∑ i ∈ range j, ∑ k ∈ range i, D pill k :=
  time_is_double_sum pill_strictMono (by decide) (by decide) j

/-- A diagramon a különbség soha nem csökken: a különbség különbsége nem negatív. -/
theorem diagram_D_nonneg (k : ℕ) : 0 ≤ D pill k := by
  match k with
  | 0 => decide
  | 1 => decide
  | (k + 2) =>
    have h := PillerOra.never_slows k
    simp only [D, S]
    rw [show k + 2 + 1 + 1 = (k + 2) + 2 by ring, show k + 2 + 1 = (k + 1) + 2 by ring,
      pill_add, pill_add, pill_add]
    omega

end IdoKezdete

#print axioms IdoKezdete.time_is_double_sum
#print axioms IdoKezdete.first_tick
#print axioms IdoKezdete.no_time_iff
#print axioms IdoKezdete.pill_iff
#print axioms IdoKezdete.diagram_first_tick
#print axioms IdoKezdete.diagram_time
#print axioms IdoKezdete.diagram_D_nonneg
