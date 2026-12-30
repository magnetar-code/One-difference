/-
  TukorZart.lean
  A tükör és a lépészártság: miért két TELJES pillérsor, és honnan jön a hatodik lépés. (2026-12-29)

  A rács, a tükör, a lépés és a `Bonthato` a `TukorPiller`-ből való: (m, n) = m + nλ, bontható ⇔ 2 ∣ a·n.

    * `ket_lepes`, `minden_lepes`: egy esemény pontosan akkor bontható minden lépésben (előre és hátra), ha már két
      egymás utáni állapotában az; páratlan a-nál ez pontosan a kétszeresek rácsa;
    * `minimalis`: ha az eredeti pálya megmarad, és az eseményhalmaz zárt a lépésre és a bontható társra, akkor a
      legkisebb ilyen halmaz páratlan a-nál a λ^j és a 2λ^j együtt, páros a-nál csak a λ^j;
    * `nem_eleg`: lépészártság nélkül a két teljes sor nem jön ki (a 2λ³ hiányozna);
    * `harom`: páratlan a-nál a lépés j-szerese pontosan akkor őrzi meg a bonthatóságot, ha 3 ∣ j;
    * `tiszta`: j lépés pontosan akkor őrzi meg a téridő-távolság előjelét, ha j páros;
    * `hat`: a legkisebb pozitív j, amely mindkettőt teljesíti: páratlan a-nál 6, páros a-nál 2.

  A tételek és a kézi bizonyítások: Dotti (ChatGPT). A tükörelv: Molnár Gábor. A gépi bizonyítás: Opus (Claude, Anthropic).
-/
import Spek.TukorPiller

namespace TukorZart

open TukorPiller

/-- A lépés visszafelé. -/
def vissza (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2 - a * p.1, p.1)

theorem vissza_lep (a : ℤ) (p : ℤ × ℤ) : vissza a (lep a p) = p ∧ lep a (vissza a p) = p := by
  constructor <;> ext <;> simp [vissza, lep]

lemma par (a : ℤ) (p : ℤ × ℤ) : Bonthato a p ↔ Even a ∨ Even p.2 := by
  rw [bont_iff, ← even_iff_two_dvd, Int.even_mul]

/-- **Két egymás utáni állapot:** mindkettő bontható ⇔ a páros, vagy az esemény kétszeres. -/
theorem ket_lepes (a : ℤ) (p : ℤ × ℤ) :
    (Bonthato a p ∧ Bonthato a (lep a p)) ↔ Even a ∨ (Even p.1 ∧ Even p.2) := by
  rw [par, par]; simp only [lep]
  by_cases h : Even a
  · simp [h]
  · simp only [h, false_or]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(Int.even_add.mp h2).mpr (h1.mul_left a), h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.add (h2.mul_left a)⟩

/-- **Minden lépésben,** előre és hátra is. -/
theorem minden_lepes (a : ℤ) (p : ℤ × ℤ) :
    (∀ j : ℕ, Bonthato a ((lep a)^[j] p) ∧ Bonthato a ((vissza a)^[j] p)) ↔ Even a ∨ (Even p.1 ∧ Even p.2) := by
  constructor
  · intro h; exact (ket_lepes a p).mp ⟨(h 0).1, (h 1).1⟩
  · rintro (h | h) j
    · exact ⟨(par _ _).mpr (Or.inl h), (par _ _).mpr (Or.inl h)⟩
    · have k : ∀ j : ℕ, (Even ((lep a)^[j] p).1 ∧ Even ((lep a)^[j] p).2) ∧
          (Even ((vissza a)^[j] p).1 ∧ Even ((vissza a)^[j] p).2) := by
        intro j
        induction j with
        | zero => exact ⟨h, h⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact ⟨⟨ih.1.2, ih.1.1.add (ih.1.2.mul_left a)⟩, ⟨ih.2.2.sub (ih.2.1.mul_left a), ih.2.1⟩⟩
      exact ⟨(par _ _).mpr (Or.inr (k j).1.2), (par _ _).mpr (Or.inr (k j).2.2)⟩

open Classical in
/-- A bontható társ: maga az esemény, ha bontható, különben a kétszerese. -/
noncomputable def tars (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := if Bonthato a p then p else (2 : ℤ) • p

/-- Megőrzi az eredeti pályát (a λ-tól), és zárt a lépésre és a bontható társra. -/
def Zart (a : ℤ) (P : Set (ℤ × ℤ)) : Prop :=
  esemeny a 0 ∈ P ∧ (∀ p ∈ P, lep a p ∈ P) ∧ ∀ p ∈ P, tars a p ∈ P

lemma lep_ket (a : ℤ) (p : ℤ × ℤ) : lep a ((2 : ℤ) • p) = (2 : ℤ) • lep a p := by
  ext <;> simp [lep] <;> ring

/-- **A legkisebb zárt eseményhalmaz:** páratlan a-nál az eredeti sor és a kétszerese, teljes egészében; páros a-nál
az eredeti sor egymaga. -/
theorem minimalis (a : ℤ) : IsLeast {P | Zart a P}
    (if Odd a then Set.range (esemeny a) ∪ Set.range (fun j => (2 : ℤ) • esemeny a j) else Set.range (esemeny a)) := by
  split_ifs with o
  · refine ⟨⟨Or.inl ⟨0, rfl⟩, ?_, ?_⟩, ?_⟩
    · rintro p (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl ⟨j + 1, esemeny_lep a j⟩
      · exact Or.inr ⟨j + 1, by simp only; rw [lep_ket, esemeny_lep]⟩
    · rintro p (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · unfold tars; split_ifs
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · have : Bonthato a ((2 : ℤ) • esemeny a j) := (par _ _).mpr (Or.inr (by simp))
        unfold tars; rw [ite_eq_left this]; exact Or.inr ⟨j, rfl⟩
    · rintro P ⟨h0, hs, ht⟩
      have e : ∀ j, esemeny a j ∈ P := fun j => by
        induction j with
        | zero => exact h0
        | succ j ih => rw [esemeny_lep]; exact hs _ ih
      have n0 : ¬ Bonthato a (esemeny a 0) := by
        rw [par]; simp only [esemeny, U]
        rintro (h | h)
        · exact (Int.not_even_iff_odd.mpr o) h
        · exact absurd h (by decide)
      have t0 := ht _ h0
      unfold tars at t0; rw [ite_eq_right n0] at t0
      have f : ∀ j, (2 : ℤ) • esemeny a j ∈ P := fun j => by
        induction j with
        | zero => exact t0
        | succ j ih => rw [esemeny_lep, ← lep_ket]; exact hs _ ih
      rintro p (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact e j
      · exact f j
  · have ev := Int.not_odd_iff_even.mp o
    refine ⟨⟨⟨0, rfl⟩, ?_, ?_⟩, ?_⟩
    · rintro p ⟨j, rfl⟩; exact ⟨j + 1, esemeny_lep a j⟩
    · rintro p ⟨j, rfl⟩; unfold tars; rw [ite_eq_left ((par _ _).mpr (Or.inl ev))]; exact ⟨j, rfl⟩
    · rintro P ⟨h0, hs, -⟩ p ⟨j, rfl⟩
      induction j with
      | zero => exact h0
      | succ j ih => rw [esemeny_lep]; exact hs _ ih

/-- A helyek (az n koordináták): a két pálya helyei pontosan az U és a 2U számok. -/
theorem helyek (a : ℤ) :
    Prod.snd '' (Set.range (esemeny a) ∪ Set.range (fun j => (2 : ℤ) • esemeny a j)) =
      {x | ∃ j, x = U a (j + 1) ∨ x = 2 * U a (j + 1)} := by
  ext x; constructor
  · rintro ⟨p, ⟨j, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr (by simp [esemeny])⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, by simp [esemeny]⟩

/-- **Lépészártság nélkül nem elég:** a Fibonacci-szabálynál a harmadik pillér maga bontható, a társa önmaga; ezért a
társakból a 2·F(3) = 4 helyű esemény kimarad. -/
theorem nem_eleg : tars 1 (esemeny 1 2) = esemeny 1 2 ∧
    ∀ j, tars 1 (esemeny 1 j) ≠ (2 : ℤ) • esemeny 1 2 := by
  have b2 : Bonthato 1 (esemeny 1 2) := (par _ _).mpr (Or.inr (by decide))
  refine ⟨by unfold tars; rw [ite_eq_left b2], fun j h => ?_⟩
  have pos : ∀ j, 0 ≤ U 1 j ∧ 1 ≤ U 1 (j + 1) := fun j => by
    induction j with
    | zero => simp [U]
    | succ j ih => refine ⟨by linarith [ih.2], ?_⟩; simp only [U]; linarith [ih.1, ih.2]
  have big : ∀ j, 5 ≤ U 1 (j + 5) := fun j => by
    induction j with
    | zero => decide
    | succ j ih =>
      have := (pos (j + 4)).1
      rw [show j + 1 + 5 = (j + 4) + 2 by ring, U]; linarith
  have h2 := congrArg Prod.snd h
  have key : ∀ j, (tars 1 (esemeny 1 j)).2 ≠ 4 := by
    intro j hj
    unfold tars at hj
    split_ifs at hj with b
    · simp only [esemeny] at hj
      match j, hj with
      | 0, hj => exact absurd hj (by decide)
      | 1, hj => exact absurd hj (by decide)
      | 2, hj => exact absurd hj (by decide)
      | 3, hj => exact absurd hj (by decide)
      | j + 4, hj => have := big j; rw [show j + 4 + 1 = j + 5 by ring] at hj; omega
    · have hb := fun e => b ((par 1 (esemeny 1 j)).mpr (Or.inr e))
      simp only [esemeny, Prod.smul_snd, smul_eq_mul] at hj hb
      exact hb ⟨1, by linarith⟩
  exact key j (by rw [h2]; decide)

/-- A lépés j-szerese megőrzi a bonthatóságot. -/
def Oriz (a : ℤ) (j : ℕ) : Prop := ∀ p, Bonthato a ((lep a)^[j] p) ↔ Bonthato a p

lemma harom_lepes {a : ℤ} (o : Odd a) (p : ℤ × ℤ) : Even ((lep a)^[3] p).2 ↔ Even p.2 := by
  have na := Int.not_even_iff_odd.mpr o
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, lep, Int.even_add, Int.even_mul, na, false_or]
  tauto

lemma oriz_harom {a : ℤ} (o : Odd a) (j : ℕ) : Oriz a (j + 3) ↔ Oriz a j := by
  have na := Int.not_even_iff_odd.mpr o
  unfold Oriz
  refine forall_congr' fun p => ?_
  rw [par, par, par, show j + 3 = 3 + j by ring, Function.iterate_add_apply]
  simp only [na, false_or]; rw [harom_lepes o]

/-- **Minden harmadik lépés:** páratlan a-nál pontosan a hárommal osztható lépésszámok őrzik meg a bonthatóságot. -/
theorem harom {a : ℤ} (o : Odd a) (j : ℕ) : Oriz a j ↔ 3 ∣ j := by
  have na := Int.not_even_iff_odd.mpr o
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => exact ⟨fun _ => dvd_zero 3, fun _ p => Iff.rfl⟩
    | 1, _ =>
      refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
      have := h (1, 0)
      rw [par, par] at this
      simp [lep, na] at this
    | 2, _ =>
      refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
      have := h (1, 0)
      rw [par, par] at this
      simp [lep, na] at this
    | j + 3, ih =>
      have hj : Oriz a j ↔ 3 ∣ j := ih j (Nat.lt_add_of_pos_right (by norm_num))
      exact (oriz_harom o j).trans (hj.trans (by omega))

/-- A téridő-távolság a rácson: m² + a·m·n − n². -/
def tav (a : ℤ) (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + a * p.1 * p.2 - p.2 ^ 2

theorem tav_lepes (a : ℤ) (p : ℤ × ℤ) (j : ℕ) : tav a ((lep a)^[j] p) = (-1) ^ j * tav a p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, mul_comm (-1), ← mul_assoc, ← ih]
    simp only [tav, lep]; ring

/-- **Tiszta boost csak páros lépésnél:** j lépés pontosan akkor őrzi meg a távolságot előjelestül, ha j páros. -/
theorem tiszta (a : ℤ) (j : ℕ) : (∀ p, tav a ((lep a)^[j] p) = tav a p) ↔ Even j := by
  constructor
  · intro h
    have := h (1, 0)
    rw [tav_lepes] at this
    by_contra n
    rw [(Nat.not_even_iff_odd.mp n).neg_one_pow] at this
    simp [tav] at this
  · intro h p; rw [tav_lepes, h.neg_one_pow, one_mul]

/-- **A hatodik lépés:** a legkisebb pozitív lépésszám, amely a tükör-bonthatóságot és a téridő-távolságot is megőrzi:
páratlan a-nál 6 (a Fibonacci-szabálynál φ⁶), páros a-nál 2. -/
theorem hat (a : ℤ) : IsLeast {j : ℕ | 0 < j ∧ Oriz a j ∧ ∀ p, tav a ((lep a)^[j] p) = tav a p} (if Odd a then 6 else 2) := by
  split_ifs with o
  · refine ⟨⟨by norm_num, (harom o 6).mpr (by decide), (tiszta a 6).mpr (by decide)⟩, ?_⟩
    rintro j ⟨h0, h1, h2⟩
    have := (harom o j).mp h1; have := ((tiszta a j).mp h2).two_dvd; omega
  · have ev := Int.not_odd_iff_even.mp o
    refine ⟨⟨by norm_num, fun p => by rw [par, par]; simp [ev], (tiszta a 2).mpr (by decide)⟩, ?_⟩
    rintro j ⟨h0, -, h2⟩
    have := ((tiszta a j).mp h2).two_dvd; omega

end TukorZart

#print axioms TukorZart.ket_lepes
#print axioms TukorZart.minden_lepes
#print axioms TukorZart.minimalis
#print axioms TukorZart.helyek
#print axioms TukorZart.nem_eleg
#print axioms TukorZart.harom
#print axioms TukorZart.tiszta
#print axioms TukorZart.hat
