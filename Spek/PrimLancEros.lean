/-
  PrimLancEros.lean
  A visszaút pályái: minden maradék végtelen sokszor, és tetszőlegesen hosszú prímmentes szakaszok.

  Kimaradó szám: sem F(n), sem 2F(n). G(h) a h-adik kimaradó szám. Pálya: x(i+1) = G(x(i)).

     `palya_letezik`        minden pozitív számból indul pálya (és a `G_egyertelmu` miatt csak egy)
     `belepes`              minden elég nagy m-re a pálya a belépése után L egyenlő lépést tesz,
                            a lépésköz az m-edik fordulat első felében 2m − 5
     `minden_maradek`       (A) bármely M ≥ 1-re minden maradék végtelen sokszor előfordul a pályán
     `prim_vegtelen_sokat`  minden prím végtelen sok pályatagot oszt, és azok összetettek
     `kijelolt_osztok`      (B) előre kijelölt, különböző prímek sorban osztanak egymás utáni tagokat
     `hosszu_primmentes`    minden k-ra végtelen sokszor van k egymás utáni összetett tag
     `nincs_lefedes`        véges sok prím egyetlen pályát sem tud lefedni
     `pillerbol_indul`      minden pozitív szám egy pillérből induló pályán van
     `piller_egyetlen`      és csak egyetlen ilyenen
     `beragadas`            közös osztó esetén az egész egyenletes szakasz prímmentes

  A két főtétel (A, B) és a kézi bizonyításuk: Dotti (OpenAI), 2027-01-01.
  Formalizálás, valamint a pillérekről és a beragadásról szóló rész: Opus (Anthropic). Az itteni út csak a fordulat első felét használja, mert ott a
  lépésköz páratlan, ezért bármely M szerint lehet 1 maradéka.
  Előzmény: a pillérekből induló táblázat általános alakja ismert; ez a pillérsor komplementerének
  diszperziója (Kimberling 1993; Kimberling és Brown 2004). A `pillerbol_indul` és a `piller_egyetlen`
  ennek a speciális esete.
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Spek.PrimLanc
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith

namespace PrimLanc

open Nat

/-- Pálya a visszaúton: minden tag a megelőző visszalépése, x(i+1) = G(x(i)). -/
def Palya (x : ℕ → ℕ) : Prop := ∀ i, Visszalep (x i) (x (i + 1))

lemma kimarado_harom {v : ℕ} (hv : Kimarado v) : 3 ≤ v := by
  by_contra hn
  have h : v < 3 := by omega
  interval_cases v
  · exact hv.1 0 rfl
  · exact hv.1 1 rfl
  · exact hv.1 3 rfl

/-- Visszafelé lépve mindig nagyobb számhoz jutunk: h < G(h). -/
lemma visszalep_no {h v : ℕ} (hv : Visszalep h v) : h < v := by
  obtain ⟨t, a1, a2⟩ := exists_turn v (kimarado_harom hv.1)
  have hc := Hc_closed t v a1 a2
  rw [hv.2] at hc
  split_ifs at hc <;> omega

/-- Minden pozitív kezdőértékből indul pálya. -/
theorem palya_letezik {a : ℕ} (ha : 1 ≤ a) : ∃ x : ℕ → ℕ, x 0 = a ∧ Palya x := by
  classical
  have hG : ∀ h : ℕ, ∃ v, 1 ≤ h → Visszalep h v := fun h => by
    by_cases hh : 1 ≤ h
    · obtain ⟨v, hv, -⟩ := G_letezik hh
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose G hG using hG
  let x : ℕ → ℕ := fun n => Nat.rec a (fun _ y => G y) n
  have hpos : ∀ n, 1 ≤ x n := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
      have h1 : Visszalep (x n) (x (n + 1)) := hG (x n) ih
      have := visszalep_no h1
      omega
  exact ⟨x, rfl, fun i => hG (x i) (hpos i)⟩

lemma palya_mono {x : ℕ → ℕ} (hx : Palya x) : StrictMono x :=
  strictMono_nat_of_lt_succ fun i => visszalep_no (hx i)

/-- A Fibonacci-számok a négyzetszámoknál is gyorsabban nőnek. -/
lemma negyzet_fib : ∀ s : ℕ, (s + 12) * (s + 12) ≤ fib (s + 12)
  | 0 => by decide
  | 1 => by decide
  | (s + 2) => by
    have h1 := negyzet_fib s
    have h2 := negyzet_fib (s + 1)
    have e : fib (s + 2 + 12) = fib (s + 12) + fib (s + 1 + 12) := Nat.fib_add_two
    nlinarith

/-- Rögzített számú lépés elég nagy fordulatban mindig elfér a fordulat első felében. -/
lemma elfer (L t : ℕ) (ht : 3 * (L + 1) + 12 ≤ t) : (L + 1) * (2 * t + 3) ≤ fib (t + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 11 := ⟨t - 11, by omega⟩
  have h := negyzet_fib s
  have e : s + 11 + 1 = s + 12 := by omega
  rw [e]
  refine le_trans ?_ h
  have h3 : 2 * (s + 11) + 3 ≤ 3 * (s + 12) := by omega
  calc (L + 1) * (2 * (s + 11) + 3) ≤ (L + 1) * (3 * (s + 12)) := Nat.mul_le_mul_left _ h3
    _ = (3 * (L + 1)) * (s + 12) := by ring
    _ ≤ (s + 12) * (s + 12) := Nat.mul_le_mul_right _ (by omega)

/-- A fordulat első felében (F(m) < v < 2F(m−1), m = t + 4) a visszalépés 2m − 5 = 2t + 3. -/
lemma also_lepes {t h : ℕ} (h1 : fib (t + 4) < h + (2 * t + 3))
    (h2 : h + (2 * t + 3) < 2 * fib (t + 3)) : Visszalep h (h + (2 * t + 3)) := by
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have m34 : fib (t + 3) ≤ fib (t + 4) := Nat.fib_mono (by omega)
  have a2 : h + (2 * t + 3) < fib (t + 5) := by omega
  refine ⟨?_, ?_⟩
  · by_contra hk
    rcases (turn_nonK t _ h1.le a2).mp hk with e | e <;> omega
  · have hc := Hc_closed t _ h1.le a2
    rw [ite_eq_right (by omega)] at hc
    omega

/-- **Belépés.** Ha a t elég nagy, a pálya valahol belép az m = t + 4-edik fordulatba, és onnan
legalább L egyenlő, 2t + 3 nagyságú lépést tesz. -/
theorem belepes {x : ℕ → ℕ} (hx : Palya x) (L N t : ℕ) (ht : 3 * (L + 2) + 12 ≤ t)
    (hN : x N ≤ t) :
    ∃ n, N < n ∧ t < x n ∧ ∀ i, i ≤ L → x (n + i) = x n + i * (2 * t + 3) := by
  classical
  have hmono := palya_mono hx
  have hel := elfer (L + 1) t (by omega)
  have htF : t < fib (t + 4) := by
    have := Nat.le_fib_add_one (t + 4); omega
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have e3 : fib (t + 3) = fib (t + 1) + fib (t + 2) := Nat.fib_add_two
  have hex : ∃ n, fib (t + 4) ≤ x n := ⟨fib (t + 4), hmono.le_apply⟩
  have hs := Nat.find_spec hex
  have hNn : N < Nat.find hex := by
    by_contra hn
    have := hmono.monotone (not_lt.mp hn)
    omega
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hprev : x n < fib (t + 4) := not_le.mp (Nat.find_min hex (show n < Nat.find hex by omega))
  rw [hn] at hs hNn
  have hstep := hx n
  have hnagy : fib (t + 4) < x (n + 1) :=
    lt_of_le_of_ne hs (hstep.1.1 (t + 4))
  have hL2 : (L + 1 + 1) * (2 * t + 3) = (L + 1) * (2 * t + 3) + (2 * t + 3) := by ring
  have hL1 : 2 * t + 3 ≤ (L + 1) * (2 * t + 3) := Nat.le_mul_of_pos_left _ (by omega)
  -- a belépő tag legfeljebb egy lépésnyire van a fordulat elejétől
  have hkicsi : x (n + 1) < fib (t + 4) + (2 * t + 3) := by
    by_contra hge
    have hm := Hc_mono (not_lt.mp hge)
    rw [hstep.2] at hm
    have m34 : fib (t + 3) ≤ fib (t + 4) := Nat.fib_mono (by omega)
    have hpos : 0 < fib (t + 2) := Nat.fib_pos.mpr (by omega)
    have hc := Hc_closed t (fib (t + 4) + (2 * t + 3)) (by omega) (by omega)
    split_ifs at hc <;> omega
  refine ⟨n + 1, hNn, by omega, ?_⟩
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' := ih (by omega)
    have hmul : (i + 1 + 1) * (2 * t + 3) ≤ (L + 1) * (2 * t + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    have r1 : (i + 1 + 1) * (2 * t + 3) = i * (2 * t + 3) + (2 * t + 3) + (2 * t + 3) := by ring
    have r2 : (i + 1) * (2 * t + 3) = i * (2 * t + 3) + (2 * t + 3) := by ring
    have hv : Visszalep (x (n + 1 + i)) (x (n + 1 + i) + (2 * t + 3)) :=
      also_lepes (by omega) (by omega)
    have := G_egyertelmu (hx (n + 1 + i)) hv
    rw [show n + 1 + (i + 1) = n + 1 + i + 1 by omega, this]
    omega

/-- Ugyanez úgy, hogy a lépésköz maradéka M szerint 1. -/
lemma belepes_mod {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 1 ≤ M) (L N B : ℕ) :
    ∃ n, N < n ∧ B < x n ∧ ∃ d, d ≡ 1 [MOD M] ∧ ∀ i, i ≤ L → x (n + i) = x n + i * d := by
  have hT : x N + B + (3 * (L + 2) + 12) + 1 ≤ M * (x N + B + (3 * (L + 2) + 12) + 1) :=
    Nat.le_mul_of_pos_left _ hM
  obtain ⟨t, htt⟩ : ∃ t, t + 1 = M * (x N + B + (3 * (L + 2) + 12) + 1) :=
    ⟨M * (x N + B + (3 * (L + 2) + 12) + 1) - 1, by omega⟩
  obtain ⟨n, h1, h2, h3⟩ := belepes hx L N t (by omega) (by omega)
  refine ⟨n, h1, by omega, 2 * t + 3, ?_, h3⟩
  have e : 2 * t + 3 = 1 + M * (2 * (x N + B + (3 * (L + 2) + 12) + 1)) := by
    have : 2 * t + 3 = 1 + 2 * (t + 1) := by ring
    rw [this, htt]; ring
  rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Egy egyenletes szakasz első M tagja között minden maradék sorra kerül. -/
lemma van_eltolas {M : ℕ} (hM : 1 ≤ M) (y a : ℕ) : ∃ i, i < M ∧ y + i ≡ a [MOD M] := by
  have hlt := Nat.mod_lt y hM
  refine ⟨(a + (M - y % M)) % M, Nat.mod_lt _ hM, ?_⟩
  calc y + (a + (M - y % M)) % M ≡ y % M + (a + (M - y % M)) [MOD M] :=
        (Nat.mod_modEq y M).symm.add (Nat.mod_modEq _ _)
    _ = a + M := by omega
    _ ≡ a [MOD M] := by simp [Nat.ModEq]

/-- **A tétel (Dotti).** A visszaút minden pályáján, minden M ≥ 1 modulusra, minden maradék végtelen
sokszor előfordul: bármely N után is van olyan tag, amely a-val kongruens modulo M. -/
theorem minden_maradek {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 1 ≤ M) (a N : ℕ) :
    ∃ n, N < n ∧ x n ≡ a [MOD M] := by
  obtain ⟨n, h1, -, d, hd, h3⟩ := belepes_mod hx hM M N 0
  obtain ⟨i, hi, hia⟩ := van_eltolas hM (x n) a
  refine ⟨n + i, by omega, ?_⟩
  rw [h3 i hi.le]
  have : x n + i * d ≡ x n + i * 1 [MOD M] := (hd.mul_left i).add_left _
  rw [mul_one] at this
  exact this.trans hia

/-- Ugyanez halmazként: az a maradékú tagok sorszámai végtelen sokan vannak. -/
theorem minden_maradek_vegtelen {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    {n | x n ≡ a [MOD M]}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨n, h1, h2⟩ := minden_maradek hx hM a N
    exact ⟨n, h2, h1⟩

/-- **B tétel (Dotti), erősebb alak.** Legyenek q(0), …, q(k−1) különböző prímek. Bármely N után van k
egymás utáni pályatag, amelyeket rendre a q(0), …, q(k−1) oszt, és mindegyik nagyobb a saját
osztójánál. -/
theorem kijelolt_osztok {x : ℕ → ℕ} (hx : Palya x) {k : ℕ} {q : ℕ → ℕ}
    (hq : ∀ i, i < k → (q i).Prime) (hinj : ∀ i j, i < k → j < k → q i = q j → i = j) (N : ℕ) :
    ∃ n, N < n ∧ ∀ i, i < k → q i ∣ x (n + i) ∧ q i < x (n + i) := by
  classical
  have hM : 1 ≤ ∏ i ∈ Finset.range k, q i :=
    Finset.prod_pos fun i hi => (hq i (Finset.mem_range.mp hi)).pos
  have hdvd : ∀ i, i < k → q i ∣ ∏ i ∈ Finset.range k, q i := fun i hi =>
    Finset.dvd_prod_of_mem q (Finset.mem_range.mpr hi)
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset (fun i => q i * i - i) q (Finset.range k)
    (fun i hi => (hq i (Finset.mem_range.mp hi)).ne_zero)
    (fun i hi j hj hij => by
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      exact (Nat.coprime_primes (hq i hi') (hq j hj')).mpr fun h => hij (hinj i j hi' hj' h))
  obtain ⟨n, h1, h2, d, hd, h3⟩ :=
    belepes_mod hx hM ((∏ i ∈ Finset.range k, q i) + k) N (∏ i ∈ Finset.range k, q i)
  obtain ⟨s, hs, hsb⟩ := van_eltolas hM (x n) b
  refine ⟨n + s, by omega, fun i hi => ?_⟩
  have hx1 : x (n + s + i) = x n + (s + i) * d := by
    rw [show n + s + i = n + (s + i) by omega]; exact h3 _ (by omega)
  have hqi := (hq i hi).one_lt
  have hle : q i ≤ ∏ i ∈ Finset.range k, q i := Nat.le_of_dvd hM (hdvd i hi)
  refine ⟨?_, by rw [hx1]; omega⟩
  rw [hx1]
  have c1 : x n + (s + i) * d ≡ x n + (s + i) * 1 [MOD q i] :=
    ((hd.of_dvd (hdvd i hi)).mul_left _).add_left _
  have c2 : x n + s + i ≡ b + i [MOD q i] := (hsb.of_dvd (hdvd i hi)).add_right i
  have c3 : b + i ≡ q i * i - i + i [MOD q i] := (hb i (Finset.mem_range.mpr hi)).add_right i
  have hii : i ≤ q i * i := Nat.le_mul_of_pos_left _ (hq i hi).pos
  rw [Nat.sub_add_cancel hii] at c3
  rw [mul_one, ← add_assoc] at c1
  exact (Nat.modEq_zero_iff_dvd).mp
    (((c1.trans c2).trans c3).trans ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right _ _)))

/-- **B tétel (Dotti).** Minden pályán, minden k-ra, bármely N után is van k egymás utáni tag, amely
mind összetett. A prímmentes szakaszoknak nincs felső határa. -/
theorem hosszu_primmentes {x : ℕ → ℕ} (hx : Palya x) (k N : ℕ) :
    ∃ n, N < n ∧ ∀ i, i < k → 1 < x (n + i) ∧ ¬ (x (n + i)).Prime := by
  obtain ⟨n, h1, h2⟩ := kijelolt_osztok hx (k := k) (q := fun i => Nat.nth Nat.Prime i)
    (fun i _ => Nat.prime_nth_prime i)
    (fun i j _ _ h => Nat.nth_injective Nat.infinite_setOfPred_prime h) N
  refine ⟨n, h1, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := h2 i hi
  have hp := Nat.prime_nth_prime i
  exact ⟨hp.one_lt.trans b, fun hpx => b.ne ((Nat.prime_dvd_prime_iff_eq hp hpx).mp a)⟩

/-- Minden prím végtelen sok pályatagot oszt, és ezek a tagok összetettek. -/
theorem prim_vegtelen_sokat {x : ℕ → ℕ} (hx : Palya x) {q : ℕ} (hq : q.Prime) (N : ℕ) :
    ∃ n, N < n ∧ q ∣ x n ∧ ¬ (x n).Prime := by
  obtain ⟨n, h1, h2⟩ := kijelolt_osztok hx (k := 1) (q := fun _ => q) (fun _ _ => hq)
    (fun i j _ _ _ => by omega) N
  obtain ⟨a, b⟩ := h2 0 one_pos
  exact ⟨n, h1, a, fun hpx => b.ne ((Nat.prime_dvd_prime_iff_eq hq hpx).mp a)⟩

/-- **Pályát nem lehet lefedni.** Bármely véges sok prímhez és bármely N-hez van az N után olyan
pályatag, amelyet egyikük sem oszt. A prímmentes Wythoff-sorok lefedőrendszere itt nem működhet. -/
theorem nincs_lefedes {x : ℕ → ℕ} (hx : Palya x) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N : ℕ) :
    ∃ n, N < n ∧ ∀ q ∈ S, ¬ q ∣ x n := by
  have hM : 1 ≤ ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).pos
  obtain ⟨n, h1, h2⟩ := minden_maradek hx hM 1 N
  refine ⟨n, h1, fun q hq hd => ?_⟩
  have a : x n ≡ 1 [MOD q] := h2.of_dvd (Finset.dvd_prod_of_mem (fun q => q) hq)
  have b : 1 ≡ 0 [MOD q] := a.symm.trans ((Nat.modEq_zero_iff_dvd).mpr hd)
  exact (hS q hq).one_lt.ne' (Nat.dvd_one.mp ((Nat.modEq_zero_iff_dvd).mp b))

/-! ### Honnan indulnak a pályák: a pillérek -/

/-- Két lépés ugyanarra a számra csak ugyanonnan érkezhet. -/
lemma visszalep_inj {h k v : ℕ} (hv : Visszalep h v) (kv : Visszalep k v) : h = k :=
  hv.2.symm.trans kv.2

/-- **Minden pozitív szám egy pillérből indul.** Bármely v ≥ 1 rajta van egy olyan pályán, amelynek a
kezdőértéke pillér (F(n) vagy 2F(n)). -/
theorem pillerbol_indul : ∀ v : ℕ, 1 ≤ v →
    ∃ x : ℕ → ℕ, Palya x ∧ ¬ Kimarado (x 0) ∧ ∃ n, x n = v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hk : Kimarado v
    · have hl : Visszalep (Hc v) v := ⟨hk, rfl⟩
      have h1 : 1 ≤ Hc v := by
        have := Hc_lt (u := 0) (by omega) hk; omega
      obtain ⟨x, hx, h0, n, hn⟩ := ih (Hc v) (visszalep_no hl) h1
      refine ⟨x, hx, h0, n + 1, G_egyertelmu (hx n) ?_⟩
      rw [hn]; exact hl
    · obtain ⟨x, h0, hx⟩ := palya_letezik hv
      exact ⟨x, hx, by rw [h0]; exact hk, 0, h0⟩

/-- **És csak egyből.** Ha két, pillérből induló pálya egyetlen számban találkozik, akkor ugyanabból a
pillérből indult, és a szám ugyanannyiadik tagja mindkettőnek. -/
theorem piller_egyetlen {x y : ℕ → ℕ} (hx : Palya x) (hy : Palya y) (x0 : ¬ Kimarado (x 0))
    (y0 : ¬ Kimarado (y 0)) : ∀ n m, x n = y m → n = m ∧ x 0 = y 0 := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => exact ⟨rfl, h⟩
    | succ m => exact absurd (by rw [h]; exact (hy m).1) x0
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact absurd (by rw [← h]; exact (hx n).1) y0
    | succ m =>
      have h1 := hx n
      rw [h] at h1
      obtain ⟨e, h0⟩ := ih m (visszalep_inj h1 (hy m))
      exact ⟨by omega, h0⟩

/-- **Beragadás.** Ha a kezdőtagnak és a lépésköznek közös prímosztója van, amely kisebb a kezdőtagnál,
akkor az egész egyenletes szakasz prímmentes, akármilyen hosszú. -/
theorem beragadas {y d q : ℕ} (hq : q.Prime) (h1 : q ∣ y) (h2 : q ∣ d) (h3 : q < y) (i : ℕ) :
    ¬ (y + i * d).Prime := by
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (dvd_add h1 (h2.mul_left i))
  have := Nat.le_add_right y (i * d)
  omega

end PrimLanc

#print axioms PrimLanc.palya_letezik
#print axioms PrimLanc.belepes
#print axioms PrimLanc.minden_maradek
#print axioms PrimLanc.minden_maradek_vegtelen
#print axioms PrimLanc.kijelolt_osztok
#print axioms PrimLanc.hosszu_primmentes
#print axioms PrimLanc.prim_vegtelen_sokat
#print axioms PrimLanc.nincs_lefedes
#print axioms PrimLanc.pillerbol_indul
#print axioms PrimLanc.piller_egyetlen
#print axioms PrimLanc.beragadas
