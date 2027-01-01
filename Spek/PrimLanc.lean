/-
  PrimLanc.lean
  Prímláncok a kimaradó számok visszaútján.

  Kimaradó szám: sem F(n), sem 2F(n). H(v) a kimaradó számok száma v-ig, G(h) a h-adik kimaradó.
  A lánc: p(i+1) = G(p(i)), és minden tagja prím.

  I. rész: a számláló zárt alakja (átvétel, hogy a fájl önálló legyen).
  II. rész (új, 2027-01-01; Dotti (OpenAI) kézi tételei nyomán):
     `G_letezik`        minden h ≥ 1-hez pontosan egy kimaradó v tartozik, amelyre H(v) = h
     `kapu`             ha v és H(v) is prím (v az m-edik fordulaton, m ≥ 7), akkor v = H(v) + 2m − 4
     `egyenletes`       a lánc egyenletes lépésközű: p(i) = p(0) + i·(2m − 4)   (m ≥ 10)
     `oszto`            r tagú láncnál minden q ≤ r prím osztja a lépésközt
     `primorial_oszto`  a q ≤ r prímek szorzata is osztja
     `korlat`           ha a q prím nem osztja a lépésközt, akkor r < q
     `het_tag`          hét tagú lánchoz 105 ∣ m − 2, ezért m ≥ 107
     `hatos_lanc`       2221, 2251, 2281, 2311, 2341, 2371 valóban lánc; `hatos_plafon`: azon a
                        fordulaton hosszabb nincs
     `nincs_vegtelen`   végig prímekből álló végtelen lánc nincs
  A prímszámtani sorozat moduláris akadálya klasszikus; G szakaszos képlete Mortici (2010) speciális esete.
  Tétel és kézi bizonyítás: Dotti. Formalizálás, és a végtelen lánc kizárása kis esetek nélkül: Opus (Anthropic).
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.ModEq

namespace PrimLanc

open Nat

/-! ## I. A zárt alak (átvétel az IdotengelyLogaritmus.lean fájlból) -/

/-- Kimaradó szám: sem Fibonacci-szám, sem egy Fibonacci-szám kétszerese. -/
def Kimarado (v : ℕ) : Prop := (∀ m, fib m ≠ v) ∧ (∀ m, 2 * fib m ≠ v)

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

/-- **A kimaradó számok zárt alakja.** Ha v az m = t+4-edik fordulaton áll:
H(v) = v − 2m + 5 − [v ≥ 2F(m−1)]. -/
theorem Hc_closed (t v : ℕ) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5)) :
    Hc v + 2 * (t + 4) + (if 2 * fib (t + 3) ≤ v then 1 else 0) = v + 5 := by
  unfold Hc
  have hk := Kc_add (fib (t + 4)) (v + 1) (by omega)
  have hb := Kc_fib t
  have hc := turn_count t v h1 h2
  split_ifs at hc ⊢ <;> omega

end Kimaradok

/-- Minden v ≥ 3 pontosan egy m ≥ 4 fordulaton áll. -/
lemma exists_turn (v : ℕ) (hv : 3 ≤ v) : ∃ t, fib (t + 4) ≤ v ∧ v < fib (t + 5) := by
  have hex : ∃ n, v < fib (n + 5) := ⟨v, by
    have := Nat.le_fib_add_one (v + 5); omega⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hp
  · rw [h0]; simpa [show fib 4 = 3 by decide] using hv
  · have := Nat.find_min hex (Nat.sub_lt hp one_pos)
    rw [show Nat.find hex - 1 + 5 = Nat.find hex + 4 by omega] at this
    exact not_lt.mp this

/-! ## II. A visszaút és a prímláncok (új) -/

section Visszaut
open Classical

lemma Hc_succ (v : ℕ) : Hc (v + 1) = Hc v + if Kimarado (v + 1) then 1 else 0 := by
  unfold Hc Kc
  rw [Finset.range_add_one (n := v + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma Hc_zero : Hc 0 = 0 := by
  unfold Hc Kc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu
  have : u = 0 := by simpa using hu
  subst this
  exact fun h => h.1 0 rfl

lemma Hc_mono : Monotone Hc := monotone_nat_of_le_succ fun v => by rw [Hc_succ]; omega

/-- Kimaradó számnál a számláló ugrik: kisebb számnál még kisebb volt. -/
lemma Hc_lt {u v : ℕ} (h : u < v) (hv : Kimarado v) : Hc u < Hc v := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have h1 := Hc_mono (show u ≤ w by omega)
  rw [Hc_succ, ite_eq_left hv]; omega

end Visszaut

/-- `Visszalep h v`: a v a h-adik kimaradó szám, vagyis v = G(h). -/
def Visszalep (h v : ℕ) : Prop := Kimarado v ∧ Hc v = h

/-- Ha van h-adik kimaradó szám, egyetlen van. -/
theorem G_egyertelmu {h v w : ℕ} (hv : Visszalep h v) (hw : Visszalep h w) : v = w := by
  rcases Nat.lt_trichotomy v w with l | l | l
  · have := Hc_lt l hw.1; rw [hv.2, hw.2] at this; omega
  · exact l
  · have := Hc_lt l hv.1; rw [hv.2, hw.2] at this; omega

lemma fib_nagy : ∀ s : ℕ, 2 * (s + 6) + 5 ≤ fib (s + 8)
  | 0 => by decide
  | 1 => by decide
  | (s + 2) => by
    have h1 := fib_nagy s
    have h2 := fib_nagy (s + 1)
    have e : fib (s + 2 + 8) = fib (s + 8) + fib (s + 1 + 8) := Nat.fib_add_two
    omega

lemma fib_nagy' {t : ℕ} (ht : 6 ≤ t) : 2 * t + 5 ≤ fib (t + 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 6 := ⟨t - 6, by omega⟩
  exact fib_nagy s

lemma fib_13 {t : ℕ} (ht : 3 ≤ t) : 2 * t + 7 ≤ fib (t + 4) := by
  rcases Nat.lt_or_ge t 6 with h | h
  · interval_cases t <;> decide
  · have := fib_nagy' h
    have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
    have l34 : fib (t + 3) < fib (t + 4) := Nat.fib_lt_fib_succ (by omega)
    omega

/-- A számláló minden határon túl nő, ezért minden h ≥ 1 sorra kerül. -/
theorem G_letezik {h : ℕ} (hh : 1 ≤ h) : ∃! v, Visszalep h v := by
  classical
  have hex : ∃ v, h ≤ Hc v := by
    refine ⟨fib (h + 6 + 4), ?_⟩
    have hc := Hc_closed (h + 6) (fib (h + 6 + 4)) le_rfl (Nat.fib_lt_fib_succ (by omega))
    have a := fib_nagy' (show 6 ≤ h + 6 by omega)
    have l23 : fib (h + 6 + 2) < fib (h + 6 + 3) := Nat.fib_lt_fib_succ (by omega)
    have e : fib (h + 6 + 4) = fib (h + 6 + 2) + fib (h + 6 + 3) := Nat.fib_add_two
    split_ifs at hc <;> omega
  have hs := Nat.find_spec hex
  have hp : Nat.find hex ≠ 0 := by
    intro h0; rw [h0, Hc_zero] at hs; omega
  obtain ⟨w, hw⟩ : ∃ w, Nat.find hex = w + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hm : Hc w < h := not_le.mp (Nat.find_min hex (show w < Nat.find hex by omega))
  rw [hw, Hc_succ] at hs
  by_cases hk : Kimarado (w + 1)
  · rw [ite_eq_left hk] at hs
    refine ⟨w + 1, ⟨hk, ?_⟩, fun u hu => G_egyertelmu hu ⟨hk, ?_⟩⟩ <;>
      rw [Hc_succ, ite_eq_left hk] <;> omega
  · rw [ite_eq_right hk] at hs; omega

/-- **A prímkapu, visszafelé olvasva.** Ha v az m = t+4-edik fordulaton áll (m ≥ 7), és v is, H(v) is
prím, akkor v a kettőzés után áll, és v = H(v) + (2m − 4). -/
theorem kapu {t v : ℕ} (ht : 3 ≤ t) (h1 : fib (t + 4) ≤ v) (h2 : v < fib (t + 5))
    (hv : Kimarado v) (pv : v.Prime) (pH : (Hc v).Prime) :
    2 * fib (t + 3) < v ∧ v = Hc v + (2 * t + 4) := by
  have hc := Hc_closed t v h1 h2
  have h13 := fib_13 ht
  have hne : 2 * fib (t + 3) ≠ v := hv.2 (t + 3)
  split_ifs at hc with hi
  · exact ⟨lt_of_le_of_ne hi hne, by omega⟩
  · exfalso
    have o1 := pv.eq_two_or_odd
    have o2 := pH.eq_two_or_odd
    omega

/-- A lánc: r darab prím, és mindegyik a megelőzőnek a visszalépése, p(i+1) = G(p(i)). -/
def Lanc (p : ℕ → ℕ) (r : ℕ) : Prop :=
  (∀ i, i < r → (p i).Prime) ∧ ∀ i, i + 1 < r → Visszalep (p i) (p (i + 1))

/-- A lánc egyetlen fordulaton belül marad (m = t + 4 ≥ 10). -/
lemma egy_fordulat {t a b : ℕ} (ht : 6 ≤ t) (a1 : fib (t + 4) ≤ a) (a2 : a < fib (t + 5))
    (pa : a.Prime) (pb : b.Prime) (hb : Visszalep a b) :
    fib (t + 4) ≤ b ∧ b < fib (t + 5) := by
  obtain ⟨kb, hH⟩ := hb
  have hab : a < b := by
    by_contra hn
    have h3 := Hc_mono (not_lt.mp hn)
    have hc := Hc_closed t a a1 a2
    rw [hH] at h3
    split_ifs at hc <;> omega
  have b3 : 3 ≤ b := by have := pa.two_le; omega
  obtain ⟨s, s1, s2⟩ := exists_turn b b3
  have hst : t ≤ s := by
    by_contra hn
    have := Nat.fib_mono (show s + 5 ≤ t + 4 by omega); omega
  have hk := kapu (by omega) s1 s2 kb pb (by rw [hH]; exact pa)
  rw [hH] at hk
  rcases Nat.eq_or_lt_of_le hst with h | h
  · subst h; exact ⟨s1, s2⟩
  · exfalso
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have hu := fib_nagy' (show 6 ≤ u by omega)
    have m1 := Nat.fib_mono (show t + 5 ≤ u + 5 by omega)
    have e5 : fib (u + 5) = fib (u + 3) + fib (u + 4) := Nat.fib_add_two
    have e4 : fib (u + 4) = fib (u + 2) + fib (u + 3) := Nat.fib_add_two
    have hk1 := hk.1
    have hk2 := hk.2
    rw [show u + 1 + 3 = u + 4 by omega] at hk1
    omega

/-- **A lánc egyenletes lépésközű.** Ha a második tagja az m = t+4-edik fordulaton áll, m ≥ 10, akkor
p(i) = p(0) + i·(2m − 4). -/
theorem egyenletes {p : ℕ → ℕ} {r t : ℕ} (hL : Lanc p r) (ht : 6 ≤ t)
    (h1 : fib (t + 4) ≤ p 1) (h2 : p 1 < fib (t + 5)) :
    ∀ i, i < r → p i = p 0 + i * (2 * t + 4) := by
  have tart : ∀ i, i + 1 < r → fib (t + 4) ≤ p (i + 1) ∧ p (i + 1) < fib (t + 5) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h1, h2⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2⟩ := ih (by omega)
      exact egy_fordulat ht a1 a2 (hL.1 _ (by omega)) (hL.1 _ hi) (hL.2 _ hi)
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    obtain ⟨a1, a2⟩ := tart i hi
    obtain ⟨k, hH⟩ := hL.2 i hi
    have hk := (kapu (by omega) a1 a2 k (hL.1 _ hi) (by rw [hH]; exact hL.1 _ (by omega))).2
    rw [hH, ih (by omega)] at hk
    rw [hk]; ring

/-- A klasszikus akadály: ha q nem osztja d-t, akkor a, a+d, …, a+(q−1)d egyike osztható q-val. -/
lemma akadaly {q a d : ℕ} (hq : q.Prime) (hd : ¬ q ∣ d) : ∃ j, j < q ∧ q ∣ a + j * d := by
  have hco : Nat.Coprime d q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hd).symm
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hq.one_lt
  have hm' : d * m ≡ 1 [MOD q] := by
    rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hq.one_lt]
  have hlt := Nat.mod_lt a hq.pos
  refine ⟨(m * (q - a % q)) % q, Nat.mod_lt _ hq.pos, ?_⟩
  have e1 : (m * (q - a % q)) % q * d ≡ q - a % q [MOD q] := by
    calc (m * (q - a % q)) % q * d ≡ m * (q - a % q) * d [MOD q] := (Nat.mod_modEq _ _).mul_right d
      _ = d * m * (q - a % q) := by ring
      _ ≡ 1 * (q - a % q) [MOD q] := hm'.mul_right _
      _ = q - a % q := one_mul _
  have e2 : a + (m * (q - a % q)) % q * d ≡ a % q + (q - a % q) [MOD q] :=
    (Nat.mod_modEq a q).symm.add e1
  rw [Nat.add_sub_cancel' hlt.le] at e2
  exact (Nat.modEq_zero_iff_dvd).mp (e2.trans ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl))

/-- **A lánc hossza megmondja, milyen prímek vannak a lépésben.** r tagú láncnál minden q ≤ r prím
osztja a 2m − 4 lépésközt. -/
theorem oszto {p : ℕ → ℕ} {r t : ℕ} (hL : Lanc p r) (hr : 2 ≤ r) (ht : 6 ≤ t)
    (h1 : fib (t + 4) ≤ p 1) (h2 : p 1 < fib (t + 5)) {q : ℕ} (hq : q.Prime) (hqr : q ≤ r) :
    q ∣ 2 * t + 4 := by
  classical
  by_contra hnd
  have hex : ∃ s, s.Prime ∧ ¬ s ∣ 2 * t + 4 := ⟨q, hq, hnd⟩
  obtain ⟨hs, hsd⟩ := Nat.find_spec hex
  have hsq : Nat.find hex ≤ q := Nat.find_min' hex ⟨hq, hnd⟩
  have hsk : Nat.find hex ≤ 2 * t + 5 := by
    have hf : (Nat.minFac (2 * t + 5)).Prime := Nat.minFac_prime (by omega)
    refine (Nat.find_min' hex ⟨hf, fun hd => ?_⟩).trans (Nat.minFac_le (by omega))
    have h1' := (Nat.dvd_sub (Nat.minFac_dvd (2 * t + 5)) hd)
    rw [show 2 * t + 5 - (2 * t + 4) = 1 by omega] at h1'
    exact hf.one_lt.ne' (Nat.dvd_one.mp h1')
  have hel := egyenletes hL ht h1 h2
  obtain ⟨j, hj, hjd⟩ := akadaly (a := p 0) hs hsd
  rw [← hel j (by omega)] at hjd
  have hje := (Nat.prime_dvd_prime_iff_eq hs (hL.1 j (by omega))).mp hjd
  have hk := hL.2 0 (by omega)
  have hk0 := kapu (by omega) h1 h2 hk.1 (hL.1 1 (by omega)) (by rw [hk.2]; exact hL.1 0 (by omega))
  rw [hk.2] at hk0
  have hn := fib_nagy' ht
  have l23 : fib (t + 2) < fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  have hpj : p 0 ≤ p j := by rw [hel j (by omega)]; exact Nat.le_add_right _ _
  omega

/-- A q ≤ r prímek szorzata (r primoriálisa) is osztja a lépésközt. -/
theorem primorial_oszto {p : ℕ → ℕ} {r t : ℕ} (hL : Lanc p r) (hr : 2 ≤ r) (ht : 6 ≤ t)
    (h1 : fib (t + 4) ≤ p 1) (h2 : p 1 < fib (t + 5)) :
    (∏ q ∈ (Finset.range (r + 1)).filter Nat.Prime, q) ∣ 2 * t + 4 := by
  refine Finset.prod_primes_dvd _ (fun q hq => (Finset.mem_filter.mp hq).2.prime) fun q hq => ?_
  have h := Finset.mem_filter.mp hq
  exact oszto hL hr ht h1 h2 h.2 (by have := Finset.mem_range.mp h.1; omega)

/-- **A plafon.** Ha egy q prím nem osztja a lépésközt, a láncnak q-nál kevesebb tagja van. -/
theorem korlat {p : ℕ → ℕ} {r t : ℕ} (hL : Lanc p r) (hr : 2 ≤ r) (ht : 6 ≤ t)
    (h1 : fib (t + 4) ≤ p 1) (h2 : p 1 < fib (t + 5)) {q : ℕ} (hq : q.Prime) (hd : ¬ q ∣ 2 * t + 4) :
    r < q := by
  by_contra hn
  exact hd (oszto hL hr ht h1 h2 hq (not_lt.mp hn))

/-- A lépésköz visszaadja a fordulat sorszámát: p(1) − p(0) = 2(m − 2), m = t + 4. -/
theorem fordulat_vissza {p : ℕ → ℕ} {r t : ℕ} (hL : Lanc p r) (hr : 2 ≤ r) (ht : 6 ≤ t)
    (h1 : fib (t + 4) ≤ p 1) (h2 : p 1 < fib (t + 5)) : p 1 = p 0 + 2 * (t + 2) := by
  have := egyenletes hL ht h1 h2 1 (by omega); omega

/-- **Hét tagú lánc** csak ott lehet, ahol 105 ∣ m − 2; ezért m ≥ 107 (m = t + 4). -/
theorem het_tag {p : ℕ → ℕ} {r t : ℕ} (hL : Lanc p r) (hr : 7 ≤ r) (ht : 6 ≤ t)
    (h1 : fib (t + 4) ≤ p 1) (h2 : p 1 < fib (t + 5)) : 105 ∣ t + 2 ∧ 107 ≤ t + 4 := by
  have a3 := oszto hL (by omega) ht h1 h2 (q := 3) (by norm_num) (by omega)
  have a5 := oszto hL (by omega) ht h1 h2 (q := 5) (by norm_num) (by omega)
  have a7 := oszto hL (by omega) ht h1 h2 (q := 7) (by norm_num) hr
  omega

/-! ### A hat tagú példa -/

lemma fordulat17 {v : ℕ} (h1 : 1974 < v) (h2 : v < 2584) : Visszalep (v - 30) v := by
  have f16 : fib 16 = 987 := by decide
  have f17 : fib 17 = 1597 := by decide
  have f18 : fib 18 = 2584 := by decide
  have a1 : fib (13 + 4) ≤ v := by rw [f17]; omega
  have a2 : v < fib (13 + 5) := by rw [f18]; omega
  refine ⟨?_, ?_⟩
  · by_contra hk
    rcases (turn_nonK 13 v a1 a2).mp hk with h | h
    · rw [f17] at h; omega
    · rw [f16] at h; omega
  · have hc := Hc_closed 13 v a1 a2
    rw [f16, ite_eq_left (by omega)] at hc
    omega

/-- **2221, 2251, 2281, 2311, 2341, 2371** hat tagú prímlánc (m = 17, lépésköz 30). -/
theorem hatos_lanc : Lanc (fun i => 2221 + i * 30) 6 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i <;> norm_num
  · have h := fordulat17 (v := 2221 + (i + 1) * 30) (by omega) (by omega)
    rwa [show 2221 + (i + 1) * 30 - 30 = 2221 + i * 30 by omega] at h

/-- A 17. fordulaton hatnál hosszabb prímlánc nincs, mert a 7 nem osztja a 30-at. -/
theorem hatos_plafon {p : ℕ → ℕ} {r : ℕ} (hL : Lanc p r) (hr : 2 ≤ r)
    (h1 : fib 17 ≤ p 1) (h2 : p 1 < fib 18) : r ≤ 6 := by
  have := korlat (t := 13) hL hr (by omega) h1 h2 (q := 7) (by norm_num) (by omega)
  omega

/-! ### Végtelen prímlánc nincs -/

/-- **Végig prímekből álló végtelen lánc nincs.** Minden prímlánc megszakad. -/
theorem nincs_vegtelen : ¬ ∃ p : ℕ → ℕ, (∀ i, (p i).Prime) ∧ ∀ i, Visszalep (p i) (p (i + 1)) := by
  rintro ⟨p, hp, hl⟩
  have no : ∀ i, p i < p (i + 1) := by
    intro i
    have hv := hl i
    by_contra hn
    have h3 : 3 ≤ p (i + 1) ∨ p (i + 1) = 2 := by have := (hp (i + 1)).two_le; omega
    rcases h3 with h3 | h3
    · obtain ⟨t, a1, a2⟩ := exists_turn _ h3
      have hc := Hc_closed t _ a1 a2
      rw [hv.2] at hc
      split_ifs at hc <;> omega
    · exact hv.1.1 3 (by rw [h3]; decide)
  have nagy : ∀ i, i ≤ p i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := no i; omega
  have h56 := nagy (54 + 1)
  obtain ⟨t, a1, a2⟩ := exists_turn (p (54 + 1)) (by omega)
  have ht : 6 ≤ t := by
    by_contra hn
    have := Nat.fib_mono (show t + 5 ≤ 10 by omega)
    rw [show fib 10 = 55 by decide] at this
    omega
  have hf : (Nat.minFac (2 * t + 5)).Prime := Nat.minFac_prime (by omega)
  have hL : Lanc (fun i => p (54 + i)) (Nat.minFac (2 * t + 5)) :=
    ⟨fun i _ => hp _, fun i _ => hl (54 + i)⟩
  have hd := oszto hL hf.two_le ht a1 a2 hf le_rfl
  have h1' := Nat.dvd_sub (Nat.minFac_dvd (2 * t + 5)) hd
  rw [show 2 * t + 5 - (2 * t + 4) = 1 by omega] at h1'
  exact hf.one_lt.ne' (Nat.dvd_one.mp h1')

end PrimLanc

#print axioms PrimLanc.G_letezik
#print axioms PrimLanc.egyenletes
#print axioms PrimLanc.primorial_oszto
#print axioms PrimLanc.het_tag
#print axioms PrimLanc.hatos_lanc
#print axioms PrimLanc.hatos_plafon
#print axioms PrimLanc.nincs_vegtelen
