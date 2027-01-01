/-
  PrimLancSuruseg.lean
  A visszaút pályáin minden maradék végtelen sokszor előfordul, de egyiknek sincs határ-aránya.

  darab x M a N = azoknak az i < N indexeknek a száma, amelyekre x(i) ≡ a (mod M).

     `darab_also`      van olyan C, hogy minden elég nagy N-re N ≤ C · darab(N)   (M ≥ 1)
     `darab_felso`     és N ≤ C · (N − darab(N)) is                              (M ≥ 2)
     `nincs_hatar`     a darab(N)/N arány nem konvergál                          (M ≥ 2)
     `arany_hullamzik` 0 < liminf < limsup < 1                                   (M ≥ 2)

  A tétel és a kézi bizonyítás: Dotti (OpenAI), 2027-01-01. Formalizálás: Opus (Anthropic).
  Az itteni út a kézi bizonyítás pontos határértékei helyett egész számos becsléseket használ: egy
  félfordulat hossza a megelőző pályarész hosszának egy állandó hányada (1/18-nál nem sokkal kevesebb).
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Spek.PrimLancEros
import Mathlib.Data.Nat.Count
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp

namespace PrimLanc

open Nat

/-- Hány olyan i < N van, amelyre x(i) ≡ a (mod M). -/
def darab (x : ℕ → ℕ) (M a N : ℕ) : ℕ := Nat.count (fun i => x i ≡ a [MOD M]) N

/-! ### Az index becslése -/

/-- Az F(s+4) fölött minden lépés legalább 2s + 3. -/
lemma lepes_min {x : ℕ → ℕ} (hx : Palya x) (s n : ℕ) (h : fib (s + 4) ≤ x n) :
    x n + (2 * s + 3) ≤ x (n + 1) := by
  have hl := hx n
  have hlt := visszalep_no hl
  obtain ⟨t, a1, a2⟩ := exists_turn _ (kimarado_harom hl.1)
  have hst : s ≤ t := by
    by_contra hn
    have : fib (t + 5) ≤ fib (s + 4) := Nat.fib_mono (by omega)
    omega
  have hc := Hc_closed t _ a1 a2
  rw [hl.2] at hc
  split_ifs at hc <;> omega

lemma index_becsles {x : ℕ → ℕ} (hx : Palya x) (s : ℕ) :
    ∀ n, n * (2 * s + 3) ≤ x n + fib (s + 4) * (2 * s + 3) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : fib (s + 4) ≤ x n
    · have := lepes_min hx s n h
      have e : (n + 1) * (2 * s + 3) = n * (2 * s + 3) + (2 * s + 3) := by ring
      omega
    · have h1 : n ≤ x n := (palya_mono hx).le_apply
      have : (n + 1) * (2 * s + 3) ≤ fib (s + 4) * (2 * s + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

lemma fel_fib (t : ℕ) (ht : 30 ≤ t) : fib (t / 2 + 4) * (t + 3) ≤ fib (t + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, t = t / 2 + u + 13 := ⟨t - t / 2 - 13, by omega⟩
  have h1 := Nat.fib_add (t / 2 + 3) (u + 9)
  have e : t / 2 + 3 + (u + 9) + 1 = t := by omega
  rw [e] at h1
  have h0 : fib t ≤ fib (t + 1) := Nat.fib_mono (by omega)
  have h2 : (t + 3) ≤ fib (u + 9 + 1) := by
    have hm : ∀ w : ℕ, 2 * w + 34 ≤ fib (w + 12) := by
      intro w
      have := negyzet_fib w
      nlinarith
    have h3 := hm (u - 2)
    have h4 : u - 2 + 12 = u + 9 + 1 := by omega
    rw [h4] at h3
    omega
  calc fib (t / 2 + 4) * (t + 3) ≤ fib (t / 2 + 3 + 1) * fib (u + 9 + 1) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ fib t := by rw [h1]; exact Nat.le_add_left _ _
    _ ≤ fib (t + 1) := h0

/-- A t + 4-edik fordulat végéig a pálya legfeljebb 18 · F(t+1)/(2t+4) lépést tesz. -/
lemma index_fordulat {x : ℕ → ℕ} (hx : Palya x) {t n : ℕ} (ht : 30 ≤ t)
    (hn : x n < fib (t + 5)) : n * (2 * t + 4) ≤ 18 * fib (t + 1) := by
  have h1 := index_becsles hx (t / 2) n
  have h2 := fel_fib t ht
  have h3 : fib (t / 2 + 4) * (2 * (t / 2) + 3) ≤ fib (t / 2 + 4) * (t + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : n * (t + 2) ≤ n * (2 * (t / 2) + 3) := Nat.mul_le_mul_left _ (by omega)
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have e3 : fib (t + 3) = fib (t + 1) + fib (t + 2) := Nat.fib_add_two
  have e2 : fib (t + 2) = fib t + fib (t + 1) := Nat.fib_add_two
  have h0 : fib t ≤ fib (t + 1) := Nat.fib_mono (by omega)
  have e : n * (2 * t + 4) = 2 * (n * (t + 2)) := by ring
  omega

/-! ### Egy egész sáv -/

/-- Általános sáv: ha a lo pillér után hi-ig minden szám kimaradó, és a lépés ott állandó d, akkor a
pálya belép, és L egyenlő lépést tesz. -/
lemma sav {x : ℕ → ℕ} (hx : Palya x) {lo hi d L N : ℕ} (hlo : ¬ Kimarado lo)
    (hsav : ∀ v, lo < v → v < hi → Kimarado v ∧ Hc v + d = v) (hd : 1 ≤ d)
    (hL : lo + (L + 2) * d ≤ hi) (hN : x N < lo) :
    ∃ n, N < n ∧ x n < lo + d ∧ ∀ i, i ≤ L → x (n + i) = x n + i * d := by
  classical
  have hmono := palya_mono hx
  have hex : ∃ n, lo ≤ x n := ⟨lo, hmono.le_apply⟩
  have hs := Nat.find_spec hex
  have hNn : N < Nat.find hex := by
    by_contra hn
    have := hmono.monotone (not_lt.mp hn)
    omega
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hprev : x n < lo := not_le.mp (Nat.find_min hex (show n < Nat.find hex by omega))
  rw [hn] at hs hNn
  have hstep := hx n
  have hnagy : lo < x (n + 1) := lt_of_le_of_ne hs fun h => hlo (h ▸ hstep.1)
  have e2 : (L + 2) * d = L * d + d + d := by ring
  have hkicsi : x (n + 1) < lo + d := by
    by_contra hge
    have hm := Hc_mono (not_lt.mp hge)
    rw [hstep.2] at hm
    have := (hsav (lo + d) (by omega) (by omega)).2
    omega
  refine ⟨n + 1, hNn, hkicsi, ?_⟩
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' := ih (by omega)
    have hmul : (i + 1) * d ≤ L * d := Nat.mul_le_mul_right _ hi
    have r2 : (i + 1) * d = i * d + d := by ring
    obtain ⟨k1, k2⟩ := hsav (x (n + 1 + i) + d) (by omega) (by omega)
    have hv : Visszalep (x (n + 1 + i)) (x (n + 1 + i) + d) := ⟨k1, by omega⟩
    have := G_egyertelmu (hx (n + 1 + i)) hv
    rw [show n + 1 + (i + 1) = n + 1 + i + 1 by omega, this]
    omega

lemma pillerF (n : ℕ) : ¬ Kimarado (fib n) := fun h => h.1 n rfl
lemma piller2F (n : ℕ) : ¬ Kimarado (2 * fib n) := fun h => h.2 n rfl

/-- A két félfordulat közös alakja: n a belépés indexe, L a lépések száma, d a lépésköz. -/
def Szakasz (x : ℕ → ℕ) (t d n L : ℕ) : Prop :=
  n ≤ 18 * (L + 3) ∧ fib (t + 1) ≤ (L + 3) * (2 * t + 4) ∧ x (n + L) < fib (t + 5) ∧
    ∀ i, i ≤ L → x (n + i) = x n + i * d

lemma hossz (K t : ℕ) (ht : 3 * (K + 3) + 30 ≤ t) :
    ∃ L, K ≤ L ∧ (L + 2) * (2 * t + 4) ≤ fib (t + 1) ∧ fib (t + 1) ≤ (L + 3) * (2 * t + 4) := by
  have h := elfer (K + 3) t (by omega)
  have hp : 0 < 2 * t + 4 := by omega
  have h1 : K + 2 ≤ fib (t + 1) / (2 * t + 4) := by
    rw [Nat.le_div_iff_mul_le hp]
    refine le_trans ?_ h
    have : (K + 3 + 1) * (2 * t + 3) = (K + 2) * (2 * t + 4) + (4 * t + 6 - (K + 2)) := by
      have e : (K + 3 + 1) * (2 * t + 3) + (K + 2) = (K + 2) * (2 * t + 4) + (4 * t + 6) := by ring
      omega
    omega
  refine ⟨fib (t + 1) / (2 * t + 4) - 2, by omega, ?_, ?_⟩
  · rw [show fib (t + 1) / (2 * t + 4) - 2 + 2 = fib (t + 1) / (2 * t + 4) by omega]
    exact Nat.div_mul_le_self _ _
  · rw [show fib (t + 1) / (2 * t + 4) - 2 + 3 = fib (t + 1) / (2 * t + 4) + 1 by omega]
    have h2 := Nat.div_add_mod (fib (t + 1)) (2 * t + 4)
    have h3 := Nat.mod_lt (fib (t + 1)) hp
    rw [Nat.add_mul, Nat.mul_comm (fib (t + 1) / (2 * t + 4))]
    omega

lemma t_lt_fib (t : ℕ) : t < fib (t + 4) := by
  have := Nat.le_fib_add_one (t + 4); omega

/-- Az első félfordulat: a lépés 2t + 3. -/
lemma also_szakasz {x : ℕ → ℕ} (hx : Palya x) (K N t : ℕ) (ht : 3 * (K + 3) + 30 ≤ t)
    (hN : x N ≤ t) : ∃ n L, N < n ∧ K ≤ L ∧ Szakasz x t (2 * t + 3) n L := by
  obtain ⟨L, hKL, h1, h2⟩ := hossz K t ht
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have e3 : fib (t + 3) = fib (t + 1) + fib (t + 2) := Nat.fib_add_two
  have h3 : (L + 2) * (2 * t + 3) ≤ (L + 2) * (2 * t + 4) := Nat.mul_le_mul_left _ (by omega)
  have hlt := t_lt_fib t
  obtain ⟨n, hn, hb, hstep⟩ := sav hx (lo := fib (t + 4)) (hi := 2 * fib (t + 3)) (d := 2 * t + 3)
    (L := L) (N := N) (pillerF _) (fun v v1 v2 => by
      have a2 : v < fib (t + 5) := by omega
      refine ⟨?_, ?_⟩
      · by_contra hk
        rcases (turn_nonK t v v1.le a2).mp hk with e | e <;> omega
      · have hc := Hc_closed t v v1.le a2
        rw [ite_eq_right (by omega)] at hc
        omega) (by omega) (by omega) (by omega)
  have e : (L + 2) * (2 * t + 3) = L * (2 * t + 3) + (2 * t + 3) + (2 * t + 3) := by ring
  have hv : x (n + L) < fib (t + 5) := by rw [hstep L le_rfl]; omega
  have hvn : x n < fib (t + 5) := by omega
  have hi := index_fordulat hx (by omega) hvn
  refine ⟨n, L, hn, hKL, ?_, h2, hv, hstep⟩
  refine Nat.le_of_mul_le_mul_right (c := 2 * t + 4) ?_ (by omega)
  calc n * (2 * t + 4) ≤ 18 * fib (t + 1) := hi
    _ ≤ 18 * ((L + 3) * (2 * t + 4)) := Nat.mul_le_mul_left _ h2
    _ = 18 * (L + 3) * (2 * t + 4) := by ring

/-- A második félfordulat: a lépés 2t + 4. -/
lemma felso_szakasz {x : ℕ → ℕ} (hx : Palya x) (K N t : ℕ) (ht : 3 * (K + 3) + 30 ≤ t)
    (hN : x N ≤ t) : ∃ n L, N < n ∧ K ≤ L ∧ Szakasz x t (2 * t + 4) n L := by
  obtain ⟨L, hKL, h1, h2⟩ := hossz K t ht
  have e5 : fib (t + 5) = fib (t + 3) + fib (t + 4) := Nat.fib_add_two
  have e4 : fib (t + 4) = fib (t + 2) + fib (t + 3) := Nat.fib_add_two
  have e3 : fib (t + 3) = fib (t + 1) + fib (t + 2) := Nat.fib_add_two
  have m12 : fib (t + 1) ≤ fib (t + 2) := Nat.fib_mono (by omega)
  have hlt := t_lt_fib t
  obtain ⟨n, hn, hb, hstep⟩ := sav hx (lo := 2 * fib (t + 3)) (hi := fib (t + 5)) (d := 2 * t + 4)
    (L := L) (N := N) (piller2F _) (fun v v1 v2 => by
      have a1 : fib (t + 4) ≤ v := by omega
      refine ⟨?_, ?_⟩
      · by_contra hk
        rcases (turn_nonK t v a1 v2).mp hk with e | e <;> omega
      · have hc := Hc_closed t v a1 v2
        rw [ite_eq_left (by omega)] at hc
        omega) (by omega) (by omega) (by omega)
  have e : (L + 2) * (2 * t + 4) = L * (2 * t + 4) + (2 * t + 4) + (2 * t + 4) := by ring
  have hv : x (n + L) < fib (t + 5) := by rw [hstep L le_rfl]; omega
  have hvn : x n < fib (t + 5) := by omega
  have hi := index_fordulat hx (by omega) hvn
  refine ⟨n, L, hn, hKL, ?_, h2, hv, hstep⟩
  refine Nat.le_of_mul_le_mul_right (c := 2 * t + 4) ?_ (by omega)
  calc n * (2 * t + 4) ≤ 18 * fib (t + 1) := hi
    _ ≤ 18 * ((L + 3) * (2 * t + 4)) := Nat.mul_le_mul_left _ h2
    _ = 18 * (L + 3) * (2 * t + 4) := by ring

/-! ### Számlálás egy sávon -/

lemma db_periodus {M : ℕ} (hM : 1 ≤ M) (y a : ℕ) :
    Nat.count (fun k => y + k ≡ a [MOD M]) M = 1 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
  obtain ⟨i, hi, hia⟩ := van_eltolas hM y a
  refine ⟨i, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hka⟩
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' y (hka.trans hia.symm)) hk hi
  · rintro rfl; exact ⟨hi, hia⟩

lemma db_tobb {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    ∀ q y : ℕ, Nat.count (fun k => y + k ≡ a [MOD M]) (M * q) = q := by
  intro q
  induction q with
  | zero => intro y; simp
  | succ q ih =>
    intro y
    have e : (fun k => y + (M * q + k) ≡ a [MOD M]) = fun k => (y + M * q) + k ≡ a [MOD M] := by
      funext k; rw [Nat.add_assoc]
    rw [Nat.mul_succ, Nat.count_add, ih y]
    simp only [← Nat.add_assoc]
    rw [db_periodus hM]

/-- Egyesével lépve B egymás utáni szám közül legfeljebb egy híján B/M ad a maradékot. -/
lemma db_hatar {M : ℕ} (hM : 1 ≤ M) (a y B : ℕ) :
    M * Nat.count (fun k => y + k ≡ a [MOD M]) B ≤ B + M ∧
      B ≤ M * Nat.count (fun k => y + k ≡ a [MOD M]) B + M := by
  have h1 := Nat.div_add_mod B M
  have h2 := Nat.mod_lt B hM
  have m1 := Nat.count_monotone (fun k => y + k ≡ a [MOD M]) (show M * (B / M) ≤ B by omega)
  have m2 := Nat.count_monotone (fun k => y + k ≡ a [MOD M])
    (show B ≤ M * (B / M + 1) by rw [Nat.mul_succ]; omega)
  rw [db_tobb hM] at m1 m2
  have n1 := Nat.mul_le_mul_left M m1
  have n2 := Nat.mul_le_mul_left M m2
  rw [Nat.mul_succ] at n2
  omega

/-- 1 maradékú lépésnél a sáv minden maradékból egyformán vesz. -/
lemma sav_egyenletes {x : ℕ → ℕ} {M d n L : ℕ} (hM : 1 ≤ M) (a : ℕ) (hd : d ≡ 1 [MOD M])
    (h : ∀ i, i ≤ L → x (n + i) = x n + i * d) :
    M * Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) ≤ L + 1 + M ∧
      L + 1 ≤ M * Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) + M := by
  have e : Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) =
      Nat.count (fun k => x n + k ≡ a [MOD M]) (L + 1) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    refine Finset.filter_congr fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h1 : x n + k * d ≡ x n + k * 1 [MOD M] := (hd.mul_left k).add_left _
    rw [mul_one] at h1
    rw [h k (by omega)]
    exact ⟨fun z => h1.symm.trans z, fun z => h1.trans z⟩
  rw [e]
  exact db_hatar hM a (x n) (L + 1)

/-- 0 maradékú lépésnél az egész sáv egyetlen maradékosztályba esik. -/
lemma sav_allando {x : ℕ → ℕ} {M d n L : ℕ} (a : ℕ) (hd : d ≡ 0 [MOD M])
    (h : ∀ i, i ≤ L → x (n + i) = x n + i * d) :
    Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) = 0 ∨
      Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) = L + 1 := by
  have key : ∀ k, k ≤ L → x (n + k) ≡ x n [MOD M] := fun k hk => by
    have h1 : x n + k * d ≡ x n + k * 0 [MOD M] := (hd.mul_left k).add_left _
    rw [h k hk]; simpa using h1
  rw [Nat.count_eq_card_filter_range]
  by_cases c : x n ≡ a [MOD M]
  · right
    rw [Finset.filter_true_of_mem, Finset.card_range]
    intro k hk
    exact (key k (by have := Finset.mem_range.mp hk; omega)).trans c
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk z
    exact c ((key k (by have := Finset.mem_range.mp hk; omega)).symm.trans z)

lemma darab_add (x : ℕ → ℕ) (M a n B : ℕ) :
    darab x M a (n + B) = darab x M a n + Nat.count (fun k => x (n + k) ≡ a [MOD M]) B :=
  Nat.count_add _ _ _

lemma darab_mono (x : ℕ → ℕ) (M a : ℕ) : Monotone (darab x M a) := Nat.count_monotone _

lemma darab_le (x : ℕ → ℕ) (M a N : ℕ) : darab x M a N ≤ N := Nat.count_le _

/-! ### Alsó és felső korlát az arányra -/

lemma fib_ketszer {k : ℕ} (hk : 1 ≤ k) : ∀ j, fib (k + j) ≤ 2 ^ j * fib k
  | 0 => by simp
  | j + 1 => by
    have h := fib_ketszer hk j
    have h1 : fib (k + (j + 1)) ≤ 2 * fib (k + j) := by
      obtain ⟨r, hr⟩ : ∃ r, k + j = r + 1 := ⟨k + j - 1, by omega⟩
      rw [show k + (j + 1) = r + 2 by omega, hr, Nat.fib_add_two]
      have := Nat.fib_le_fib_succ (n := r)
      omega
    calc fib (k + (j + 1)) ≤ 2 * fib (k + j) := h1
      _ ≤ 2 * (2 ^ j * fib k) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (j + 1) * fib k := by ring

/-- **Alsó korlát.** Minden maradék legalább egy állandó arányban szerepel: N ≤ C · darab(N). -/
theorem darab_also {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    ∃ C N₀ : ℕ, ∀ N, N₀ ≤ N → N ≤ C * darab x M a N := by
  refine ⟨72 * 2 ^ M * M, fib (3 * (2 * M + 3 + 3) + 30 + x 0 + M + 1 + 5), fun N hN => ?_⟩
  have hmono := palya_mono hx
  have hxN : N ≤ x N := hmono.le_apply
  have hp5 : 3 ≤ fib (3 * (2 * M + 3 + 3) + 30 + x 0 + M + 1 + 5) := by
    have := Nat.le_fib_add_one (3 * (2 * M + 3 + 3) + 30 + x 0 + M + 1 + 5); omega
  obtain ⟨t, a1, a2⟩ := exists_turn (x N) (by omega)
  have ht : 3 * (2 * M + 3 + 3) + 30 + x 0 + M + 1 ≤ t := by
    by_contra hn
    have : fib (t + 5) ≤ fib (3 * (2 * M + 3 + 3) + 30 + x 0 + M + 1 + 5) := Nat.fib_mono (by omega)
    omega
  have hdm := Nat.div_add_mod t M
  have hml := Nat.mod_lt t hM
  obtain ⟨t', ht'⟩ : ∃ t', t' + 1 = M * (t / M) := ⟨M * (t / M) - 1, by omega⟩
  obtain ⟨n, L, -, hKL, -, h2, h3, h4⟩ := also_szakasz hx (2 * M + 3) 0 t' (by omega) (by omega)
  have hnL : n + L < N := by
    refine hmono.lt_iff_lt.mp (lt_of_lt_of_le (lt_of_lt_of_le h3 ?_) a1)
    exact Nat.fib_mono (by omega)
  have hd : 2 * t' + 3 ≡ 1 [MOD M] := by
    have e : 2 * t' + 3 = 1 + M * (2 * (t / M)) := by
      have : 2 * t' + 3 = 1 + 2 * (t' + 1) := by ring
      rw [this, ht']; ring
    rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]
  obtain ⟨-, hc⟩ := sav_egyenletes hM a hd h4
  have hsum := darab_add x M a n (L + 1)
  have hle := darab_mono x M a (show n + (L + 1) ≤ N by omega)
  have hcD : Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) ≤ darab x M a N := by omega
  have hMc := Nat.mul_le_mul_left M hcD
  have hL3 : L + 3 ≤ 4 * (M * darab x M a N) := by omega
  have hi := index_fordulat hx (by omega) a2
  have hf : fib (t + 1) ≤ 2 ^ M * fib (t' + 1) := by
    have h := fib_ketszer (k := t' + 1) (by omega) (t - t')
    rw [show t' + 1 + (t - t') = t + 1 by omega] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hg : fib (t' + 1) ≤ (L + 3) * (2 * t + 4) := h2.trans (Nat.mul_le_mul_left _ (by omega))
  have hN1 : N ≤ 18 * 2 ^ M * (L + 3) := by
    refine Nat.le_of_mul_le_mul_right (c := 2 * t + 4) ?_ (by omega)
    calc N * (2 * t + 4) ≤ 18 * fib (t + 1) := hi
      _ ≤ 18 * (2 ^ M * ((L + 3) * (2 * t + 4))) :=
        Nat.mul_le_mul_left _ (hf.trans (Nat.mul_le_mul_left _ hg))
      _ = 18 * 2 ^ M * (L + 3) * (2 * t + 4) := by ring
  calc N ≤ 18 * 2 ^ M * (L + 3) := hN1
    _ ≤ 18 * 2 ^ M * (4 * (M * darab x M a N)) := Nat.mul_le_mul_left _ hL3
    _ = 72 * 2 ^ M * M * darab x M a N := by ring

/-- Két különböző maradékosztály együtt legfeljebb N tagot ad. -/
lemma ket_osztaly (x : ℕ → ℕ) {M : ℕ} (hM : 2 ≤ M) (a : ℕ) :
    ∀ N, darab x M a N + darab x M (a + 1) N ≤ N := by
  intro N
  induction N with
  | zero => simp [darab]
  | succ N ih =>
    unfold darab at ih ⊢
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h1 : x N ≡ a [MOD M]
    · have h2 : ¬ x N ≡ a + 1 [MOD M] := fun h2 => by
        have h3 : a + 0 ≡ a + 1 [MOD M] := h1.symm.trans h2
        have h4 : 0 ≡ 1 [MOD M] := Nat.ModEq.add_left_cancel' a h3
        have := Nat.ModEq.eq_of_lt_of_lt h4 (by omega) (by omega)
        omega
      rw [ite_eq_left h1, ite_eq_right h2]; omega
    · rw [ite_eq_right h1]
      split_ifs <;> omega

/-- **Felső korlát.** Ha M ≥ 2, a többi maradék is legalább egy állandó arányban szerepel. -/
theorem darab_felso {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 2 ≤ M) (a : ℕ) :
    ∃ C N₀ : ℕ, ∀ N, N₀ ≤ N → N ≤ C * (N - darab x M a N) := by
  obtain ⟨C, N₀, h⟩ := darab_also hx (show 1 ≤ M by omega) (a + 1)
  refine ⟨C, N₀, fun N hN => (h N hN).trans (Nat.mul_le_mul_left _ ?_)⟩
  have := ket_osztaly x hM a N
  omega

/-! ### Nincs határérték -/

/-- Ha az arány l-hez tartana, akkor egy hosszú sávon belül is l volna az arány. -/
lemma sav_arany {x : ℕ → ℕ} {M a N₀ n L : ℕ} {l ε : ℝ}
    (h0 : ∀ N, N₀ ≤ N → |(darab x M a N : ℝ) - l * N| ≤ ε * N) (hε : 0 ≤ ε) (hn : N₀ ≤ n)
    (hnL : n ≤ 18 * (L + 3)) :
    |(Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) : ℝ) - l * (L + 1)| ≤
      111 * ε * (L + 1) := by
  have h1 := h0 n hn
  have h2 := h0 (n + (L + 1)) (by omega)
  have e := darab_add x M a n (L + 1)
  have e' : (darab x M a (n + (L + 1)) : ℝ) = darab x M a n +
      Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) := by exact_mod_cast e
  rw [e'] at h2
  push_cast at h2
  have hr : (n : ℝ) ≤ 18 * ((L : ℝ) + 3) := by exact_mod_cast hnL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hb : ε * (n : ℝ) + ε * ((n : ℝ) + ((L : ℝ) + 1)) ≤ 111 * ε * ((L : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hr hε, mul_nonneg hε hL0]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **9. tétel, első rész (Dotti).** Minden pályán, minden M ≥ 2-re és minden maradékra: az első N tag
között a maradék aránya N → ∞ mellett nem konvergál. -/
theorem nincs_hatar {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 2 ≤ M) (a : ℕ) :
    ¬ ∃ l : ℝ, Filter.Tendsto (fun N : ℕ => (darab x M a N : ℝ) / N) Filter.atTop (nhds l) := by
  rintro ⟨l, hl⟩
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hεp : (0 : ℝ) < 1 / (888 * M) := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hl _ hεp
  have h0 : ∀ N, N₀ + 1 ≤ N → |(darab x M a N : ℝ) - l * N| ≤ 1 / (888 * M) * N := by
    intro N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h := (hN₀ N (by omega)).le
    rw [Real.dist_eq] at h
    have e : (darab x M a N : ℝ) - l * N = ((darab x M a N : ℝ) / N - l) * N := by
      field_simp
    rw [e, abs_mul, abs_of_pos hNp]
    exact mul_le_mul_of_nonneg_right h hNp.le
  have e111 : 111 * (1 / (888 * (M : ℝ))) = 1 / (8 * M) := by field_simp; norm_num
  -- a fordulatok kiválasztása
  have hT : ∀ B : ℕ, B + 1 ≤ M * (B + 1) := fun B => Nat.le_mul_of_pos_left _ (by omega)
  set B := 3 * (8 * M + 3) + 30 + x (N₀ + 1) + 2 with hB
  have hTB := hT B
  -- egyenletes sáv: az arány 1/M
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = M * (B + 1) := ⟨M * (B + 1) - 1, by omega⟩
  obtain ⟨n, L, hn, hKL, hs1, -, -, hs⟩ := also_szakasz hx (8 * M) (N₀ + 1) t (by omega) (by omega)
  have hd : 2 * t + 3 ≡ 1 [MOD M] := by
    have e : 2 * t + 3 = 1 + M * (2 * (B + 1)) := by
      have : 2 * t + 3 = 1 + 2 * (t + 1) := by ring
      rw [this, ht]; ring
    rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]
  obtain ⟨c1, c2⟩ := sav_egyenletes (show 1 ≤ M by omega) a hd hs
  have b1 := sav_arany h0 hεp.le hn.le hs1
  rw [e111] at b1
  -- állandó sáv: az arány 0 vagy 1
  obtain ⟨t', ht'⟩ : ∃ t', t' + 2 = M * (B + 1) := ⟨M * (B + 1) - 2, by omega⟩
  obtain ⟨n', L', hn', hKL', hs1', -, -, hs'⟩ :=
    felso_szakasz hx (8 * M) (N₀ + 1) t' (by omega) (by omega)
  have hd' : 2 * t' + 4 ≡ 0 [MOD M] := by
    have e : 2 * t' + 4 = 0 + M * (2 * (B + 1)) := by
      have : 2 * t' + 4 = 2 * (t' + 2) := by ring
      rw [this, ht']; ring
    rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]
  have c' := sav_allando a hd' hs'
  have b2 := sav_arany h0 hεp.le hn'.le hs1'
  rw [e111] at b2
  generalize Nat.count (fun k => x (n + k) ≡ a [MOD M]) (L + 1) = c at c1 c2 b1
  generalize Nat.count (fun k => x (n' + k) ≡ a [MOD M]) (L' + 1) = c₀ at c' b2
  have c1R : (M : ℝ) * c ≤ L + 1 + M := by exact_mod_cast c1
  have c2R : (L : ℝ) + 1 ≤ M * c + M := by exact_mod_cast c2
  have hLR : 8 * (M : ℝ) ≤ L := by exact_mod_cast hKL
  have hL'0 : (0 : ℝ) ≤ L' := Nat.cast_nonneg L'
  -- M-mel szorozva
  have s1 : |(M : ℝ) * c - M * l * (L + 1)| ≤ (L + 1) / 8 := by
    have e : (M : ℝ) * c - M * l * (L + 1) = M * (c - l * (L + 1)) := by ring
    rw [e, abs_mul, abs_of_pos hM0]
    calc (M : ℝ) * |(c : ℝ) - l * (L + 1)| ≤ M * (1 / (8 * M) * (L + 1)) :=
          mul_le_mul_of_nonneg_left b1 hM0.le
      _ = (L + 1) / 8 := by field_simp
  have s2 : |(M : ℝ) * c₀ - M * l * (L' + 1)| ≤ (L' + 1) / 8 := by
    have e : (M : ℝ) * c₀ - M * l * (L' + 1) = M * (c₀ - l * (L' + 1)) := by ring
    rw [e, abs_mul, abs_of_pos hM0]
    calc (M : ℝ) * |(c₀ : ℝ) - l * (L' + 1)| ≤ M * (1 / (8 * M) * (L' + 1)) :=
          mul_le_mul_of_nonneg_left b2 hM0.le
      _ = (L' + 1) / 8 := by field_simp
  rw [abs_le] at s1 s2
  have hLp : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hLp' : (0 : ℝ) < (L' : ℝ) + 1 := by linarith
  -- az egyenletes sávból 3/4 ≤ M·l ≤ 5/4
  have u1 : 3 / 4 ≤ (M : ℝ) * l := by
    by_contra hneg
    have := mul_lt_mul_of_pos_right (not_le.mp hneg) hLp
    linarith [s1.2]
  have u2 : (M : ℝ) * l ≤ 5 / 4 := by
    by_contra hneg
    have := mul_lt_mul_of_pos_right (not_le.mp hneg) hLp
    linarith [s1.1]
  rcases c' with h | h
  · rw [h] at s2
    have := mul_le_mul_of_nonneg_right u1 hLp'.le
    push_cast at s2
    linarith [s2.1]
  · rw [h] at s2
    have := mul_le_mul_of_nonneg_right u2 hLp'.le
    have := mul_le_mul_of_nonneg_right hMR hLp'.le
    push_cast at s2
    linarith [s2.2]

/-- **9. tétel (Dotti).** Minden pályán, minden M ≥ 2-re és minden a maradékra az arány örökké
hullámzik: 0 < liminf < limsup < 1. -/
theorem arany_hullamzik {x : ℕ → ℕ} (hx : Palya x) {M : ℕ} (hM : 2 ≤ M) (a : ℕ) :
    0 < Filter.liminf (fun N : ℕ => (darab x M a N : ℝ) / N) Filter.atTop ∧
    Filter.liminf (fun N : ℕ => (darab x M a N : ℝ) / N) Filter.atTop <
      Filter.limsup (fun N : ℕ => (darab x M a N : ℝ) / N) Filter.atTop ∧
    Filter.limsup (fun N : ℕ => (darab x M a N : ℝ) / N) Filter.atTop < 1 := by
  have f0 : ∀ N : ℕ, 0 ≤ (darab x M a N : ℝ) / N := fun N => by positivity
  have f1 : ∀ N : ℕ, (darab x M a N : ℝ) / N ≤ 1 := fun N =>
    div_le_one_of_le₀ (by exact_mod_cast darab_le x M a N) (Nat.cast_nonneg N)
  have bA : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ => (darab x M a N : ℝ) / N) :=
    Filter.isBoundedUnder_of ⟨1, f1⟩
  have bB : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun N : ℕ => (darab x M a N : ℝ) / N) :=
    Filter.isBoundedUnder_of ⟨0, f0⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, N₀, h⟩ := darab_also hx (show 1 ≤ M by omega) a
    have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    refine lt_of_lt_of_le (show (0 : ℝ) < 1 / (C + 1) by positivity) ?_
    refine Filter.le_liminf_of_le bA.isCoboundedUnder_ge ?_
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 1)] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1 : (N : ℝ) ≤ C * darab x M a N := by exact_mod_cast h N (by omega)
    rw [div_le_div_iff₀ hC hNp]
    have : (0 : ℝ) ≤ darab x M a N := Nat.cast_nonneg _
    nlinarith
  · refine lt_of_le_of_ne (Filter.liminf_le_limsup bA bB) fun h => ?_
    exact nincs_hatar hx hM a ⟨_, tendsto_of_liminf_eq_limsup h rfl bA bB⟩
  · obtain ⟨C, N₀, h⟩ := darab_felso hx hM a
    have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    refine lt_of_le_of_lt ?_ (show 1 - 1 / ((C : ℝ) + 1) < 1 by
      have : 0 < 1 / ((C : ℝ) + 1) := by positivity
      linarith)
    refine Filter.limsup_le_of_le bB.isCoboundedUnder_le ?_
    filter_upwards [Filter.eventually_ge_atTop (N₀ + 1)] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hle := darab_le x M a N
    have h1 : (N : ℝ) ≤ C * ((N : ℝ) - darab x M a N) := by
      have := h N (by omega)
      have h2 : ((N - darab x M a N : ℕ) : ℝ) = (N : ℝ) - darab x M a N := by
        rw [Nat.cast_sub hle]
      rw [← h2]; exact_mod_cast this
    have h3 : (darab x M a N : ℝ) ≤ N := by exact_mod_cast hle
    have e : 1 - 1 / ((C : ℝ) + 1) = C / (C + 1) := by field_simp; ring
    rw [e, div_le_div_iff₀ hNp hC]
    nlinarith

end PrimLanc

#print axioms PrimLanc.index_fordulat
#print axioms PrimLanc.darab_also
#print axioms PrimLanc.darab_felso
#print axioms PrimLanc.nincs_hatar
#print axioms PrimLanc.arany_hullamzik
