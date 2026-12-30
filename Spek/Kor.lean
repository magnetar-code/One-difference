/-
  Kor.lean
  A kör: néhány elv, és az egész lánc egyetlen tételben, oda és vissza. (2026-12-29)

  Az elveket nem bizonyítjuk; feltevések. A tétel azt mondja: HA ezek állnak, AKKOR az egész lánc következik.

  Az elvek (`Elvek`):
    1. van legkisebb különbség, d (`legkisebb`);
    2. van egy sor, amely 0-ból és d-ből indul, mindkét irányban fut, a két előzőből áll össze, és nem áll meg
       (`benne`, `kezdet`, `szabaly`, `nem_all_meg`);
    3. az első különbség a legkisebb (`elso`). Ez ugyanaz, mint a „mínusz egy”: `minusz_egy_ugyanaz`;
    4. minden tükörszimmetrikus: az események halmaza a legkisebb, amely megőrzi az eredeti sort, és zárt a lépésre és a
       tükör szerint szétváló társra (`tukor`).

  Ami következik (`kor`): egész számok; a Fibonacci-szabály, mindkét irányban; φ; a megmaradó nagyság; a két teljes
  pillérsor; a 7 mint első kimaradó; a pillérek üteme; és öt út, amely mind ugyanoda visz vissza: az első különbségre.

  `letezik`: az elvek nem mondanak ellent egymásnak. `kell_*`: egyik elv sem hagyható el.

  Az elvek és a kör gondolata: Molnár Gábor. A felhasznált tételek: Dotti (ChatGPT), Sol-6 (ChatGPT) és Opus; lásd az
  egyes fájlokat. Az összefoglaló tétel és a gépi bizonyítás: Opus (Claude, Anthropic).
-/
import Spek.TukorZart
import Spek.PillerSzam
import Spek.OtodikUt
import Spek.HetesMaximum
import Spek.MinuszEgy

namespace Kor

open Real Filter Topology Mertekegyseg PillerSzam

/-- **Az elvek.** -/
structure Elvek (G : AddSubgroup ℝ) (d A B : ℝ) (x : ℤ → ℝ) (P : Set (ℤ × ℤ)) : Prop where
  legkisebb : Legkisebb G d
  benne : ∀ n, x n ∈ G
  kezdet : x 0 = 0 ∧ x 1 = d
  szabaly : Ketiranyu A B x
  nem_all_meg : ¬∃ M, ∀ n, |x n| ≤ M
  elso : x 2 - x 0 = d
  tukor : ∀ a : ℤ, (a : ℝ) = A → IsLeast {Q | TukorZart.Zart a Q} P

/-! ### A „mínusz egy” és a „legkisebb első különbség” ugyanaz az elv -/

/-- A szabály két iránya −λ és 1/λ; a szorzatuk −1, az összegük −A. Tehát az összeg pontosan akkor −1, ha A = 1, és
pontosan akkor, ha az első különbség a legkisebb. -/
theorem minusz_egy_ugyanaz {A d l : ℝ} (hd : 0 < d) (hl : 0 < l) (h : l ^ 2 = A * l + 1) {x : ℤ → ℝ}
    (h0 : x 0 = 0) (h1 : x 1 = d) (hx : Ketiranyu A 1 x) :
    -l * l⁻¹ = -1 ∧ (-l + l⁻¹ = -1 ↔ A = 1) ∧ (-l + l⁻¹ = -1 ↔ x 2 - x 0 = d) := by
  have hi : l⁻¹ = l - A := inv_eq_of_mul_eq_one_right (by linear_combination h)
  have e2 := hx 0; norm_num at e2; rw [h0, h1] at e2
  have k : -l + l⁻¹ = -1 ↔ A = 1 := by rw [hi]; constructor <;> intro q <;> linarith
  refine ⟨by field_simp, k, k.trans ?_⟩
  rw [e2, h0]
  constructor
  · rintro rfl; ring
  · intro q; exact mul_right_cancel₀ hd.ne' (by linarith)

/-! ### Segédtételek -/

lemma U_cast : ∀ n, TukorPiller.U 1 n = (IdoCsalad.U 1 n : ℤ)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [TukorPiller.U, IdoCsalad.U_rec, U_cast (n + 1), U_cast n]; push_cast; ring

/-- A két pálya helyei pontosan a diagram pillérei. -/
lemma hely_piller (v : ℕ) :
    (v : ℤ) ∈ {x : ℤ | ∃ j, x = TukorPiller.U 1 (j + 1) ∨ x = 2 * TukorPiller.U 1 (j + 1)} ↔ IdoCsalad.Piller 1 v := by
  simp only [Set.mem_ofPred_eq, IdoCsalad.Piller, U_cast]
  constructor
  · rintro ⟨j, h | h⟩
    · exact Or.inl ⟨j + 1, by omega, by exact_mod_cast h.symm⟩
    · exact Or.inr ⟨j + 1, by omega, by exact_mod_cast h.symm⟩
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    · exact ⟨j, Or.inl (by exact_mod_cast h.symm)⟩
    · exact ⟨j, Or.inr (by exact_mod_cast h.symm)⟩

lemma U_het : ∀ a n, HetesMaximum.U a n = IdoCsalad.U a n
  | _, 0 => rfl
  | _, 1 => rfl
  | a, n + 2 => by rw [HetesMaximum.U, IdoCsalad.U_rec, U_het a (n + 1), U_het a n]

/-- Az első kimaradó szám a 7. -/
lemma het : (∀ v, 1 ≤ v → v < 7 → IdoCsalad.Piller 1 v) ∧ ¬ IdoCsalad.Piller 1 7 := by
  have e : ∀ v, HetesMaximum.P 1 1 1 2 v ↔ IdoCsalad.Piller 1 v := fun v => by
    rw [← HetesMaximum.piller_iff]
    simp only [HetesMaximum.Piller, IdoCsalad.Piller, U_het]
    constructor
    · rintro ⟨n, hn, h | h⟩
      · exact Or.inl ⟨n, hn, h⟩
      · exact Or.inr ⟨n, hn, h⟩
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · exact ⟨n, hn, Or.inl h⟩
      · exact ⟨n, hn, Or.inr h⟩
  have h := (HetesMaximum.het_iff (x := 1) (y := 1) (a := 1) (k := 2) le_rfl le_rfl le_rfl (by norm_num)).mpr
    ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun v h1 h7 => (e v).mp (h.2.1 v h1 h7), fun k => h.2.2 ((e 7).mpr k)⟩

lemma lam_fi : Spektrum.lam 1 = goldenRatio := by unfold Spektrum.lam goldenRatio; norm_num

open Classical in
/-- Az események közül a pillérek száma v-ig. -/
noncomputable def darab (P : Set (ℤ × ℤ)) (v : ℕ) : ℕ := ((Finset.Icc 1 v).filter fun n : ℕ => (n : ℤ) ∈ Prod.snd '' P).card

/-! ### A kör -/

/-- **A kör, oda.** Az elvekből sorban minden következik. -/
theorem oda {G : AddSubgroup ℝ} {d A B : ℝ} {x : ℤ → ℝ} {P : Set (ℤ × ℤ)} (h : Elvek G d A B x P) :
    -- 1. minden érték a legkisebb különbség egész számú többszöröse
    (∀ y, y ∈ G ↔ ∃ n : ℤ, y = n * d) ∧
    -- 2. a szabály a Fibonacci-szabály, előre és visszafelé
    (A = 1 ∧ B = 1 ∧ ∀ n : ℕ, x n / d = Nat.fib n ∧ x (-n) / d = (-1) ^ (n + 1) * Nat.fib n) ∧
    -- 3. a φ következmény
    Tendsto (fun n : ℕ => x (n + 1) / x n) atTop (𝓝 goldenRatio) ∧
    -- 4. a megmaradó: minden lépésben ugyanakkora, váltakozó előjellel
    (∀ n, x (n + 2) ^ 2 - x (n + 2) * x (n + 1) - x (n + 1) ^ 2 = -(x (n + 1) ^ 2 - x (n + 1) * x n - x n ^ 2)) ∧
    (∀ n, |x (n + 1) ^ 2 - x (n + 1) * x n - x n ^ 2| = d ^ 2) ∧
    -- 5. pontosan két teljes pillérsor
    (∀ v : ℕ, (v : ℤ) ∈ Prod.snd '' P ↔ ∃ n, 1 ≤ n ∧ (v = Nat.fib n ∨ v = 2 * Nat.fib n)) ∧
    -- 6. az első kimaradó szám a 7
    ((∀ v : ℕ, 1 ≤ v → v < 7 → (v : ℤ) ∈ Prod.snd '' P) ∧ ((7 : ℕ) : ℤ) ∉ Prod.snd '' P) ∧
    -- 7. az idő-tengely lemaradásának üteme
    Tendsto (fun v : ℕ => (darab P v : ℝ) / log v) atTop (𝓝 (2 / log goldenRatio)) := by
  obtain ⟨hA, hB, hf⟩ := fibonacci h.legkisebb h.szabaly h.kezdet.1 h.kezdet.2 h.benne h.elso h.nem_all_meg
  have hd := h.legkisebb.1.2
  subst hA hB
  have hP : P = Set.range (TukorPiller.esemeny 1) ∪ Set.range (fun j => (2 : ℤ) • TukorPiller.esemeny 1 j) := by
    have m := TukorZart.minimalis 1
    rw [ite_eq_left (by decide)] at m
    exact (h.tukor 1 (by norm_num)).unique m
  have hv : ∀ v : ℕ, (v : ℤ) ∈ Prod.snd '' P ↔ IdoCsalad.Piller 1 v := fun v => by
    rw [hP, TukorZart.helyek]; exact hely_piller v
  have st : ∀ n, x (n + 2) ^ 2 - x (n + 2) * x (n + 1) - x (n + 1) ^ 2 =
      -(x (n + 1) ^ 2 - x (n + 1) * x n - x n ^ 2) := fun n => by rw [h.szabaly n]; ring
  refine ⟨fun y => minden_egesz h.legkisebb, ⟨rfl, rfl, hf⟩, ?_, st, ?_, ?_, ?_, ?_⟩
  · refine tendsto_fib_succ_div_fib_atTop.congr fun n => ?_
    have a1 := (hf n).1; have a2 := (hf (n + 1)).1
    push_cast at a2
    rw [← a1, ← a2, div_div_div_cancel_right₀ hd.ne']
  · intro n
    induction n using Int.induction_on with
    | zero => simp [h.kezdet.1, h.kezdet.2]
    | succ n ih => rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, st, abs_neg, ih]
    | pred n ih =>
      have := st (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 2 = -n + 1 by ring, show -(n : ℤ) - 1 + 1 = -n by ring] at this
      rw [show -(n : ℤ) - 1 + 1 = -n by ring, ← abs_neg, ← this, ih]
  · intro v
    rw [hv]; simp only [IdoCsalad.Piller, IdoCsalad.U_one]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · exact ⟨k, hk, Or.inl e.symm⟩
      · exact ⟨k, hk, Or.inr e.symm⟩
    · rintro ⟨k, hk, e | e⟩
      · exact Or.inl ⟨k, hk, e.symm⟩
      · exact Or.inr ⟨k, hk, e.symm⟩
  · exact ⟨fun v h1 h7 => (hv v).mpr (het.1 v h1 h7), fun k => het.2 ((hv 7).mp k)⟩
  · have u : Visszafejtes.Utem 1 (2 / log (Spektrum.lam 1)) := IdoCsalad.lag_family le_rfl
    rw [lam_fi] at u
    refine Tendsto.congr (fun v => ?_) u
    congr 2
    unfold darab IdoCsalad.Dn
    congr 1
    ext n; simp only [Finset.mem_filter, hv]

open Visszafejtes in
/-- **A kör, vissza.** Bármely egész b szabályt nézünk, ha az öt út közül akár egyetlen ugyanazt mutatja, mint az
elvekből kapott világ, akkor b = 1: a szabály első különbsége a legkisebb. A főegység értéke mind a négy zárt képletben
az első különbség négyzete, a legkisebbel mérve: 1. -/
theorem vissza {G : AddSubgroup ℝ} {d A B : ℝ} {x : ℤ → ℝ} {P : Set (ℤ × ℤ)} (h : Elvek G d A B x P) :
    (∀ b : ℕ, 0 < b →
      [(b : ℝ) * d = x 2 - x 0,
        ∃ n, Spektrum.p b n = Spektrum.p 1 n ∧ Spektrum.p b (n + 2) = Spektrum.p 1 (n + 2),
        ∃ V, Tendsto (szoras b) atTop (𝓝 V) ∧ Tendsto (szoras 1) atTop (𝓝 V),
        ∃ C, Utem b C ∧ Tendsto (fun v : ℕ => (darab P v : ℝ) / log v) atTop (𝓝 C),
        gam b = gam 1,
        NegyMegfigyelo.psi (gam b) = NegyMegfigyelo.psi (gam 1)].TFAE) ∧
    (∀ C V : ℝ, Tendsto (fun v : ℕ => (darab P v : ℝ) / log v) atTop (𝓝 C) → Tendsto (szoras 1) atTop (𝓝 V) →
      (4 * V + 1) / V ^ 2 = ((x 2 - x 0) / d) ^ 2 ∧ 4 * sinh (2 / C) ^ 2 = ((x 2 - x 0) / d) ^ 2 ∧
        4 * (gam 1 ^ 2 - 1) = ((x 2 - x 0) / d) ^ 2 ∧ ((x 2 - x 0) / d) ^ 2 = 1) := by
  have hd := h.legkisebb.1.2
  have hv := (oda h).2.2.2.2.2.2.2
  have u1 : Utem 1 (2 / log (Spektrum.lam 1)) := IdoCsalad.lag_family le_rfl
  have ek : ∀ C, Tendsto (fun v : ℕ => (darab P v : ℝ) / log v) atTop (𝓝 C) ↔ Utem 1 C := fun C => by
    constructor
    · intro k; rw [tendsto_nhds_unique k hv, ← lam_fi]; exact u1
    · intro k; rw [tendsto_nhds_unique k u1, lam_fi]; exact hv
  refine ⟨fun b hb => ?_, fun C V hC hV => ?_⟩
  · have t := OtodikUt.ot_ut hb one_pos
    have e : (b : ℝ) * d = x 2 - x 0 ↔ b = 1 := by
      rw [h.elso]
      constructor
      · intro k
        have : (b : ℝ) = 1 := mul_right_cancel₀ hd.ne' (by linarith)
        exact_mod_cast this
      · rintro rfl; simp
    simp only [ek]
    rw [e]; exact t
  · have k := kozos one_pos ((ek C).mp hC) hV
    rw [h.elso, div_self hd.ne']
    norm_num at k ⊢
    exact ⟨k.2.1, k.2.2.1, k.2.2.2.1⟩

/-! ### Az elvek nem ellentmondók -/

/-- Mindkét irányban futó egész sor, bármely egész A-val és ±1-es B-vel. -/
lemma ketiranyu_van (A B : ℤ) (hB : B * B = 1) : ∃ x : ℤ → ℤ, x 0 = 0 ∧ x 1 = 1 ∧ ∀ n, x (n + 2) = A * x (n + 1) + B * x n := by
  let e : Equiv.Perm (ℤ × ℤ) :=
    { toFun := fun p => (p.2, A * p.2 + B * p.1)
      invFun := fun p => (B * (p.2 - A * p.1), p.1)
      left_inv := fun p => by ext <;> simp; linear_combination p.1 * hB
      right_inv := fun p => by ext <;> simp; linear_combination (p.2 - A * p.1) * hB }
  have s : ∀ n : ℤ, (e ^ (n + 1)) (0, 1) = e ((e ^ n) (0, 1)) := fun n => by
    rw [add_comm, zpow_add, zpow_one]; rfl
  refine ⟨fun n => ((e ^ n) (0, 1)).1, by simp, by simp [e], fun n => ?_⟩
  have h1 := s n; have h2 := s (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring] at h2
  simp only
  rw [h2, h1]; rfl

lemma egesz_legkisebb : Legkisebb (AddSubgroup.zmultiples (1 : ℝ)) 1 := by
  refine ⟨⟨AddSubgroup.mem_zmultiples 1, one_pos⟩, ?_⟩
  rintro y ⟨hy, y0⟩
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  rw [zsmul_eq_mul, mul_one] at y0 ⊢
  have : (0 : ℤ) < n := by exact_mod_cast y0
  exact_mod_cast this

lemma egesz_benne (n : ℤ) : (n : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
  AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩

/-- Pozitív A-val és B = 1-gyel a sor minden határon túl nő. -/
lemma no {A : ℤ} (hA : 1 ≤ A) {x : ℤ → ℤ} (h0 : x 0 = 0) (h1 : x 1 = 1) (h : ∀ n, x (n + 2) = A * x (n + 1) + 1 * x n) :
    ¬∃ M : ℝ, ∀ n, |(x n : ℝ)| ≤ M := by
  have k : ∀ n : ℕ, 0 ≤ x n ∧ 1 ≤ x (n + 1) ∧ (n : ℤ) ≤ x (n + 2) := by
    intro n
    induction n with
    | zero => have := h 0; norm_num at this ⊢; rw [h0, h1] at *; exact ⟨le_rfl, le_rfl, by nlinarith⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e := h n; have e' := h (n + 1)
      rw [show (n : ℤ) + 1 + 2 = n + 3 by ring, show (n : ℤ) + 1 + 1 = n + 2 by ring] at e'
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, show (n : ℤ) + 1 + 2 = n + 3 by ring]
      exact ⟨by linarith, by nlinarith, by nlinarith⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have a := (k n).2.2
  have b := (le_abs_self _).trans (hM (n + 2))
  have c : (n : ℝ) ≤ (x (n + 2) : ℝ) := by exact_mod_cast a
  linarith

/-- **Az elvek nem mondanak ellent egymásnak:** van világ, amelyben mind áll. -/
theorem letezik : ∃ G d A B x P, Elvek G d A B x P := by
  obtain ⟨x, h0, h1, h⟩ := ketiranyu_van 1 1 (by norm_num)
  have h2 := h 0; norm_num [h0, h1] at h2
  refine ⟨AddSubgroup.zmultiples (1 : ℝ), 1, 1, 1, fun n => x n,
    Set.range (TukorPiller.esemeny 1) ∪ Set.range (fun j => (2 : ℤ) • TukorPiller.esemeny 1 j), egesz_legkisebb, fun n => egesz_benne _,
    ⟨by simp [h0], by simp [h1]⟩, fun n => by exact_mod_cast h n, no le_rfl h0 h1 h, by simp [h0, h2],
    fun a ha => ?_⟩
  have : a = 1 := by exact_mod_cast ha
  subst this
  have m := TukorZart.minimalis 1
  rwa [ite_eq_left (by decide)] at m

/-! ### Egyik elv sem hagyható el -/

/-- **Az „első különbség a legkisebb” nélkül** a Pell-szabály is jó: minden más feltétel áll, de A = 2. -/
theorem kell_az_elso : ∃ x : ℤ → ℝ, (∀ n, x n ∈ AddSubgroup.zmultiples (1 : ℝ)) ∧ x 0 = 0 ∧ x 1 = 1 ∧ Ketiranyu 2 1 x ∧
    (¬∃ M, ∀ n, |x n| ≤ M) ∧ x 2 - x 0 = 2 := by
  obtain ⟨x, h0, h1, h⟩ := ketiranyu_van 2 1 (by norm_num)
  have h2 := h 0; norm_num [h0, h1] at h2
  exact ⟨fun n => x n, fun n => egesz_benne _, by simp [h0], by simp [h1],
    fun n => by have := congrArg (Int.cast (R := ℝ)) (h n); push_cast at this; exact this,
    no (by norm_num) h0 h1 h, by simp [h0, h2]⟩

/-- **A „nem áll meg” nélkül** a hatos kör is jó: 0, 1, 1, 0, −1, −1, … (B = −1). -/
theorem kell_a_novekedes : ∃ x : ℤ → ℝ, (∀ n, x n ∈ AddSubgroup.zmultiples (1 : ℝ)) ∧ x 0 = 0 ∧ x 1 = 1 ∧
    Ketiranyu 1 (-1) x ∧ x 2 - x 0 = 1 ∧ ∃ M, ∀ n, |x n| ≤ M := by
  obtain ⟨x, h0, h1, h⟩ := ketiranyu_van 1 (-1) (by norm_num)
  have h2 := h 0; norm_num [h0, h1] at h2
  have hk : Ketiranyu 1 (-1) fun n => (x n : ℝ) := fun n => by
    have := congrArg (Int.cast (R := ℝ)) (h n); push_cast at this; exact this
  exact ⟨fun n => x n, fun n => egesz_benne _, by simp [h0], by simp [h1], hk, by simp [h0, h2], hatos_korlat hk⟩

/-- **A legkisebb különbség nélkül** (minden valós szám megengedett) a szabály második száma bármi lehet, például 2. -/
theorem kell_a_legkisebb : (¬∃ d, Legkisebb (⊤ : AddSubgroup ℝ) d) ∧ ∃ x : ℤ → ℝ, (∀ n, x n ∈ (⊤ : AddSubgroup ℝ)) ∧
    x 0 = 0 ∧ x 1 = 1 ∧ x 2 - x 0 = 1 ∧ Ketiranyu 1 2 x ∧ ¬∃ M, ∀ n, |x n| ≤ M := by
  constructor
  · rintro ⟨d, ⟨-, d0⟩, hm⟩
    have := hm ⟨AddSubgroup.mem_top (d / 2), by positivity⟩
    linarith
  · have s : ∀ n : ℤ, (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 ∧ (2 : ℝ) ^ (n + 2) = 2 ^ n * 4 ∧ (-1 : ℝ) ^ (n + 1) = -(-1) ^ n ∧
        (-1 : ℝ) ^ (n + 2) = (-1) ^ n := fun n => by
      refine ⟨by rw [zpow_add₀ (by norm_num)]; norm_num, by rw [zpow_add₀ (by norm_num)]; norm_num,
        by rw [zpow_add₀ (by norm_num)]; norm_num, by rw [zpow_add₀ (by norm_num)]; norm_num⟩
    refine ⟨fun n => (2 ^ n - (-1) ^ n) / 3, fun n => AddSubgroup.mem_top _, by norm_num, by norm_num, by norm_num,
      fun n => ?_, ?_⟩
    · obtain ⟨a, b, c, e⟩ := s n
      simp only [a, b, c, e]; ring
    · rintro ⟨M, hM⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (3 * M + 1)
      have h := (le_abs_self _).trans (hM n)
      have p : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have q : (-1 : ℝ) ^ n ≤ 1 := by rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] <;> norm_num
      simp only [zpow_natCast] at h
      linarith

/-- **A tükörelv nélkül** a puszta sor elég volna; akkor az első kimaradó szám a 4, nem a 7. -/
theorem kell_a_tukor : (∀ v, 1 ≤ v → v < 4 → ∃ n, Nat.fib n = v) ∧ ¬∃ n, Nat.fib n = 4 := by
  constructor
  · intro v h1 h4
    interval_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · rintro ⟨n, hn⟩
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> revert hn <;> decide
    · have := Nat.fib_mono h
      have e : Nat.fib 5 = 5 := rfl
      omega

end Kor

#print axioms Kor.minusz_egy_ugyanaz
#print axioms Kor.oda
#print axioms Kor.vissza
#print axioms Kor.letezik
#print axioms Kor.kell_az_elso
#print axioms Kor.kell_a_novekedes
#print axioms Kor.kell_a_legkisebb
#print axioms Kor.kell_a_tukor
