/-
  TukorPiller.lean
  Miért két pillérsor? „Azért, mert tükörszimmetrikus minden.” (Molnár Gábor, 2026-12-29)

  Az események rácsa: (m, n) = m + n·λ, λ² = aλ + 1. A tükör a két irányt cseréli fel (λ ↔ −1/λ = a − λ), a rácson
  (m, n) ↦ (m + a·n, −n). A k-adik pillér maga a λ^j; a helye az n koordináta, U(j).

  Kérdés: egy eseményt fel lehet-e bontani a rácson belül egy tükörszimmetrikus és egy tükörellentétes részre?
    * a kétszerese mindig felbontható (`ketszeres`): a tükör kettes rendű;
    * a pillérek k-szorosai pontosan akkor mind felbonthatók, ha a·k páros (`mikor`);
    * a legkisebb ilyen szorzó: páratlan a-nál 2, páros a-nál 1 (`legkisebb_szorzo`); a Fibonacci-szabálynál tehát 2;
    * ott a két rész a Lucas-szám és a Fibonacci-szám (`reszek`): 2φⁿ = L(n) + F(n)√5;
    * a puszta tükörkép viszont nem ad új sort (`tukorkep_helye`): a helye ugyanaz, csak az oldala más.

  A válasz: Molnár Gábor. A tételek alakja és a gépi bizonyítás: Opus (Claude, Anthropic).
-/
import Mathlib

namespace TukorPiller

/-- A tükör a rácson. -/
def tukor (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + a * p.2, -p.2)

theorem ketszer_vissza (a : ℤ) (p : ℤ × ℤ) : tukor a (tukor a p) = p := by
  ext <;> simp [tukor]

/-- A lépés: szorzás λ-val. A tükör és a lépés szorzata: a másik irány lépése. -/
def lep (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1 + a * p.2)

/-- A tükrözött esemény λ-szorosa helyett a másik gyökkel, (a − λ)-val szoroz: a két irány cserél. -/
theorem iranycsere (a : ℤ) (p : ℤ × ℤ) :
    tukor a (lep a p) = (a * (tukor a p).1 - (lep a (tukor a p)).1, a * (tukor a p).2 - (lep a (tukor a p)).2) := by
  ext <;> simp [tukor, lep] <;> ring

/-- Felbontható: egy tükörszimmetrikus és egy tükörellentétes rácsesemény összege. -/
def Bonthato (a : ℤ) (p : ℤ × ℤ) : Prop := ∃ e o, tukor a e = e ∧ tukor a o = -o ∧ p = e + o

theorem bont_iff (a : ℤ) (p : ℤ × ℤ) : Bonthato a p ↔ 2 ∣ a * p.2 := by
  constructor
  · rintro ⟨⟨e1, e2⟩, ⟨o1, o2⟩, he, ho, rfl⟩
    simp only [tukor, Prod.mk.injEq, Prod.neg_mk] at he ho
    have : e2 = 0 := by omega
    subst this
    refine ⟨-o1, ?_⟩
    simp only [Prod.mk_add_mk, zero_add]; linarith [ho.1]
  · rintro ⟨c, hc⟩
    refine ⟨(p.1 + c, 0), (-c, p.2), by simp [tukor], ?_, by ext <;> simp⟩
    ext
    · simp only [tukor, Prod.neg_mk]; linarith
    · simp [tukor]

/-- **Általában, bármilyen tükörre:** a kétszeres mindig felbomlik, mert a tükör kettes rendű. -/
theorem ketszeres {G : Type*} [AddCommGroup G] (σ : G →+ G) (h : ∀ x, σ (σ x) = x) (x : G) :
    ∃ e o, σ e = e ∧ σ o = -o ∧ 2 • x = e + o :=
  ⟨x + σ x, x - σ x, by rw [map_add, h, add_comm], by rw [map_sub, h, neg_sub], by rw [two_nsmul]; abel⟩

def U (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * U a (n + 1) + U a n

/-- A (j+1)-edik pillér mint esemény: λ^(j+1) = U(j) + U(j+1)·λ. -/
def esemeny (a : ℤ) (j : ℕ) : ℤ × ℤ := (U a j, U a (j + 1))

theorem esemeny_lep (a : ℤ) (j : ℕ) : esemeny a (j + 1) = lep a (esemeny a j) := by
  ext
  · rfl
  · simp only [esemeny, lep, U]; ring

/-- A pillérek k-szorosai pontosan akkor bonthatók fel mind, ha a·k páros. -/
theorem mikor (a : ℤ) (k : ℤ) : (∀ j, Bonthato a (k • esemeny a j)) ↔ 2 ∣ a * k := by
  constructor
  · intro h
    have := (bont_iff _ _).mp (h 0)
    simpa [esemeny, U] using this
  · intro h j
    rw [bont_iff]
    obtain ⟨c, hc⟩ := h
    exact ⟨c * U a (j + 1), by simp only [esemeny, Prod.smul_mk, smul_eq_mul]; linear_combination U a (j + 1) * hc⟩

/-- **Miért éppen kettő:** a legkisebb pozitív szorzó, amellyel minden pillér felbomlik a tükör szerint,
páratlan a-nál a 2, páros a-nál az 1. -/
theorem legkisebb_szorzo (a : ℤ) :
    IsLeast {k : ℤ | 0 < k ∧ ∀ j, Bonthato a (k • esemeny a j)} (if Odd a then 2 else 1) := by
  constructor
  · refine ⟨by split_ifs <;> norm_num, (mikor _ _).mpr ?_⟩
    split_ifs with h
    · exact Dvd.intro_left a rfl
    · rw [mul_one]; exact (Int.not_odd_iff_even.mp h).two_dvd
  · rintro k ⟨h0, h⟩
    have h := (mikor _ _).mp h
    split_ifs with o
    · have : 2 ∣ k := by
        rcases Int.even_mul.mp (even_iff_two_dvd.mpr h) with q | q
        · exact absurd q (Int.not_even_iff_odd.mpr o)
        · exact q.two_dvd
      exact Int.le_of_dvd h0 this
    · omega

/-- A háromszorozás a Fibonacci-szabálynál nem jó. -/
theorem harom_nem : ¬ ∀ j, Bonthato 1 ((3 : ℤ) • esemeny 1 j) := by rw [mikor]; decide

/-- A Fibonacci-szabálynál a pillér maga nem, a kétszerese igen; és ez a legkisebb. -/
theorem fibonacci : IsLeast {k : ℤ | 0 < k ∧ ∀ j, Bonthato 1 (k • esemeny 1 j)} 2 := by
  simpa using legkisebb_szorzo 1

/-- **A két rész:** 2φⁿ⁺¹ = L(n+1) + F(n+1)·√5, ahol √5 = 2φ − 1 = (−1, 2). A szimmetrikus rész a Lucas-szám, az
ellentétes a Fibonacci-szám √5-szöröse. (L(n+1) = F(n+1) + 2F(n).) -/
theorem reszek (n : ℕ) :
    (2 : ℤ) • esemeny 1 n = (U 1 (n + 1) + 2 * U 1 n, 0) + U 1 (n + 1) • ((-1, 2) : ℤ × ℤ) ∧
      tukor 1 (U 1 (n + 1) + 2 * U 1 n, 0) = (U 1 (n + 1) + 2 * U 1 n, 0) ∧ tukor 1 (-1, 2) = -(-1, 2) := by
  refine ⟨?_, by simp [tukor], by simp [tukor]⟩
  ext
  · simp [esemeny]
  · simp [esemeny, mul_comm]

/-- **Amit a tükör nem ad:** a tükörkép helye ugyanaz a szám, csak a másik oldalon. Új sor tehát nem a tükörképből jön. -/
theorem tukorkep_helye (a : ℤ) (p : ℤ × ℤ) : |(tukor a p).2| = |p.2| := by simp [tukor]

/-- **A diagram tükre** (v ↦ F(m+2) − v az F(m)-nél induló fordulaton): a második sor tagja, 2F(m−1), és a Lucas-szám,
L(m−1) = F(m) + F(m−2), egymás tükörképe. Itt m = j + 2. -/
theorem diagram_tukre (j : ℕ) : U 1 (j + 4) - 2 * U 1 (j + 1) = U 1 (j + 2) + U 1 j := by
  simp only [U]; ring

end TukorPiller

#print axioms TukorPiller.bont_iff
#print axioms TukorPiller.ketszeres
#print axioms TukorPiller.mikor
#print axioms TukorPiller.legkisebb_szorzo
#print axioms TukorPiller.harom_nem
#print axioms TukorPiller.fibonacci
#print axioms TukorPiller.reszek
#print axioms TukorPiller.tukorkep_helye
#print axioms TukorPiller.diagram_tukre
