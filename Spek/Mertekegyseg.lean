/-
  Mertekegyseg.lean
  „Mert ez a választott mértékegység. És a legkisebb lehetséges különbség.” (Molnár Gábor, 2026-12-29)

  Eddig feltettük, hogy a sor egész számokból áll. Itt ez következik: ha a különbségek között van legkisebb (d),
  és abban mérünk, akkor minden érték egész, és a legkisebb különbség maga az 1.

    * `minden_egesz`   : ami a legkisebb különbségben mérhető, az annak egész számú többszöröse;
    * `mertek_egy`     : d-vel mérve pontosan az egész számok maradnak, és a legkisebb pozitív az 1;
    * `egyseg_mindegy` : a mértékegység a szabály a számát nem változtatja meg (a arány, nem hossz);
    * `a_egesz`        : az a ezért egész és legalább 1, valós a-ból indulva is;
    * `elso_kulonbseg` : a = 1 pontosan akkor, ha már az első lépés különbsége a legkisebb lehetséges.

  A gondolat: Molnár Gábor. A tételek alakja és a gépi bizonyítás: Opus (Claude, Anthropic).
-/
import Mathlib

namespace Mertekegyseg

/-- d a legkisebb különbség: benne van a G-ben, pozitív, és nincs nála kisebb pozitív. G az értékek halmaza, amelyben
bármely kettő különbsége is érték. -/
def Legkisebb (G : AddSubgroup ℝ) (d : ℝ) : Prop := IsLeast {g : ℝ | g ∈ G ∧ 0 < g} d

theorem minden_egesz {G : AddSubgroup ℝ} {d : ℝ} (h : Legkisebb G d) {x : ℝ} : x ∈ G ↔ ∃ n : ℤ, x = n * d := by
  obtain ⟨⟨hd, h0⟩, hm⟩ := h
  constructor
  · intro hx
    refine ⟨⌊x / d⌋, ?_⟩
    have hr : x - ⌊x / d⌋ * d ∈ G := by
      rw [← zsmul_eq_mul]; exact G.sub_mem hx (G.zsmul_mem hd _)
    have r0 : 0 ≤ x - ⌊x / d⌋ * d := by
      have := (le_div_iff₀ h0).mp (Int.floor_le (x / d)); linarith
    have r1 : x - ⌊x / d⌋ * d < d := by
      have := (div_lt_iff₀ h0).mp (Int.lt_floor_add_one (x / d)); linarith
    by_contra n
    exact absurd (hm ⟨hr, lt_of_le_of_ne r0 fun e => n (by linarith)⟩) (not_le.mpr r1)
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]; exact G.zsmul_mem hd n

/-- **Az egység:** a legkisebb különbségben mérve pontosan az egész számok jönnek ki; a legkisebb pozitív az 1. -/
theorem mertek_egy {G : AddSubgroup ℝ} {d : ℝ} (h : Legkisebb G d) (y : ℝ) :
    (∃ x ∈ G, y = x / d) ↔ ∃ n : ℤ, y = n := by
  have h0 : d ≠ 0 := h.1.2.ne'
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, rfl⟩ := (minden_egesz h).mp hx
    exact ⟨n, by field_simp⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n * d, (minden_egesz h).mpr ⟨n, rfl⟩, by field_simp⟩

/-- Ha nincs legkisebb különbség, akkor bármilyen kicsi van. -/
theorem nincs_legkisebb {G : AddSubgroup ℝ} (hG : ∃ g ∈ G, 0 < g) (h : ¬ ∃ d, Legkisebb G d) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ G, 0 < g ∧ g < ε := by
  by_contra n
  push Not at n
  obtain ⟨g, hg, g0⟩ := hG
  apply h
  have hne : G ≠ ⊥ := by rintro rfl; rw [AddSubgroup.mem_bot] at hg; exact g0.ne' hg
  exact AddSubgroup.exists_isLeast_pos hne hε (Set.disjoint_left.mpr fun x hx hi => absurd (n x hx hi.1) (not_le.mpr hi.2))

/-- A szabály: a következő = a · a mostani + az előző. -/
def Szabaly (a : ℝ) (x : ℕ → ℝ) : Prop := ∀ n, x (n + 2) = a * x (n + 1) + x n

/-- Más mértékegységben ugyanaz a szabály, ugyanazzal az a-val: az a arány, nem függ az egységtől. -/
theorem egyseg_mindegy {a c : ℝ} (hc : c ≠ 0) (x : ℕ → ℝ) : Szabaly a (fun n => c * x n) ↔ Szabaly a x := by
  constructor
  · intro h n; have := h n; simp only at this
    exact mul_left_cancel₀ hc (by linear_combination this)
  · intro h n; simp only; rw [h n]; ring

/-- **Az a egész:** ha a 0-ból és a legkisebb különbségből indulunk, és minden érték G-ben marad, akkor az a egész;
ha pozitív, legalább 1. Az a-ról előre csak annyit teszünk fel, hogy valós szám. -/
theorem a_egesz {G : AddSubgroup ℝ} {d a : ℝ} (h : Legkisebb G d) {x : ℕ → ℝ} (hx : Szabaly a x) (h0 : x 0 = 0) (h1 : x 1 = d)
    (hG : ∀ n, x n ∈ G) : ∃ k : ℤ, a = k ∧ (0 < a → 1 ≤ k) := by
  obtain ⟨k, hk⟩ := (minden_egesz h).mp (hG 2)
  have e : a * d = k * d := by rw [← hk, hx 0, h0, h1]; ring
  have ek : a = k := mul_right_cancel₀ h.1.2.ne' e
  refine ⟨k, ek, fun p => ?_⟩
  have : (0 : ℝ) < k := ek ▸ p
  exact_mod_cast this

/-- **Az első különbség:** az első lépés két végpontjának különbsége mindig a · d, tehát legalább d. Pontosan akkor a
legkisebb lehetséges, ha a = 1. -/
theorem elso_kulonbseg {G : AddSubgroup ℝ} {d a : ℝ} (h : Legkisebb G d) {x : ℕ → ℝ} (hx : Szabaly a x) (h0 : x 0 = 0)
    (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) (ha : 0 < a) :
    d ≤ x 2 - x 0 ∧ (x 2 - x 0 = d ↔ a = 1) := by
  have hd := h.1.2
  have e : x 2 - x 0 = a * d := by rw [hx 0, h0, h1]; ring
  refine ⟨h.2 ⟨G.sub_mem (hG 2) (hG 0), by rw [e]; positivity⟩, ?_⟩
  rw [e]
  constructor
  · intro k; exact mul_right_cancel₀ hd.ne' (by linarith)
  · rintro rfl; ring

/-- **Összefoglalva:** legkisebb különbség, abban mérve, és az első különbség maga a legkisebb: ez a Fibonacci-sor. -/
theorem fibonacci {G : AddSubgroup ℝ} {d a : ℝ} (h : Legkisebb G d) {x : ℕ → ℝ} (hx : Szabaly a x) (h0 : x 0 = 0)
    (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) (ha : 0 < a) (hk : x 2 - x 0 = d) : ∀ n, x n / d = Nat.fib n := by
  have a1 := (elso_kulonbseg h hx h0 h1 hG ha).2.mp hk
  have hd := h.1.2.ne'
  have : ∀ n, x n = Nat.fib n * d ∧ x (n + 1) = Nat.fib (n + 1) * d := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hx n, a1, ih.1, ih.2, Nat.fib_add_two]; push_cast; ring
  intro n; rw [(this n).1]; field_simp

end Mertekegyseg

#print axioms Mertekegyseg.minden_egesz
#print axioms Mertekegyseg.mertek_egy
#print axioms Mertekegyseg.nincs_legkisebb
#print axioms Mertekegyseg.egyseg_mindegy
#print axioms Mertekegyseg.a_egesz
#print axioms Mertekegyseg.elso_kulonbseg
#print axioms Mertekegyseg.fibonacci
