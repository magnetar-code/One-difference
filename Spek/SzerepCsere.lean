/-
A szerepcsere: a fémes szabály egy lépése a téridő síkján egy boost, és utána az idő és a tér felcserélése.
A kérdés, a diagram és a fényóra iránya: Molnár Gábor. A lánc ötlete (hetes → szabály → szerepcsere → fényóra):
ChatGPT (6-os modell, OpenAI), Molnár Gáborral beszélgetve, 2026. december 27.
A pontos kimondás és a formalizálás: Opus (Claude, Anthropic), 2026. december 27.

Egy térirány és az idő (1 + 1 dimenzió), c = 1. Hogy a lépések előjelet váltanak, a tanulmányban korábban is
benne volt. A csere nem a téridő szimmetriája: az intervallum előjelét megfordítja.
-/
import Spek.TerfogatPontok

namespace SzerepCsere

open Real
set_option autoImplicit false

/-- Boost s rapiditással a (t, x) síkon. -/
noncomputable def boost (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * cosh s + p.2 * sinh s, p.1 * sinh s + p.2 * cosh s)

/-- Az idő és a tér szerepcseréje. -/
def csere (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

/-- Az intervallum négyzete: t² − x². -/
def I (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2 ^ 2

/-- A két fényirány: t + x és t − x. -/
def f (p : ℝ × ℝ) : ℝ := p.1 + p.2
def g (p : ℝ × ℝ) : ℝ := p.1 - p.2

/-- Egy lépés: az egyik fényirány λ-szoros, a másik −1/λ-szoros. -/
noncomputable def lepes (l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((l * f p - g p / l) / 2, (l * f p + g p / l) / 2)

variable {l : ℝ} {p q : ℝ × ℝ}

lemma I_fg : I p = f p * g p := by unfold I f g; ring

/-- **A két fényirányban:** az egyik λ-szorosára nyúlik, a másik −1/λ-szorosára. -/
theorem fenyiranyok : f (lepes l p) = l * f p ∧ g (lepes l p) = -(g p / l) := by
  constructor <;> (simp only [lepes, f, g]; ring)

/-- **Egy lépés = boost, aztán szerepcsere.** A boost rapiditása ln λ. -/
theorem boost_es_csere (hl : 0 < l) : lepes l p = csere (boost (log l) p) := by
  have c := cosh_log hl
  have s := sinh_log hl
  refine Prod.ext ?_ ?_
  · show (l * (p.1 + p.2) - (p.1 - p.2) / l) / 2 = p.1 * sinh (log l) + p.2 * cosh (log l)
    rw [c, s]; field_simp; ring
  · show (l * (p.1 + p.2) + (p.1 - p.2) / l) / 2 = p.1 * cosh (log l) + p.2 * sinh (log l)
    rw [c, s]; field_simp; ring

/-- A boost megőrzi az intervallumot, a csere megfordítja az előjelét. -/
theorem boost_I (s : ℝ) : I (boost s p) = I p := by
  show (p.1 * cosh s + p.2 * sinh s) ^ 2 - (p.1 * sinh s + p.2 * cosh s) ^ 2 = p.1 ^ 2 - p.2 ^ 2
  linear_combination (p.1 ^ 2 - p.2 ^ 2) * cosh_sq s

theorem csere_I : I (csere p) = -I p := by unfold I csere; ring

/-- **Minden lépés időszerűből térszerűt csinál, és fordítva:** az intervallum előjelet vált. -/
theorem elojel (hl : 0 < l) : I (lepes l p) = -I p := by rw [boost_es_csere hl, csere_I, boost_I]

/-- **Két lépés tiszta boost,** kétszeres rapiditással. -/
theorem ket_lepes (hl : 0 < l) : lepes l (lepes l p) = boost (2 * log l) p := by
  rw [boost_es_csere hl, boost_es_csere hl]
  refine Prod.ext ?_ ?_
  · show (p.1 * sinh (log l) + p.2 * cosh (log l)) * sinh (log l) +
      (p.1 * cosh (log l) + p.2 * sinh (log l)) * cosh (log l) = p.1 * cosh (2 * log l) + p.2 * sinh (2 * log l)
    rw [cosh_two_mul, sinh_two_mul]; ring
  · show (p.1 * sinh (log l) + p.2 * cosh (log l)) * cosh (log l) +
      (p.1 * cosh (log l) + p.2 * sinh (log l)) * sinh (log l) = p.1 * sinh (2 * log l) + p.2 * cosh (2 * log l)
    rw [cosh_two_mul, sinh_two_mul]; ring

/-- **A fény az egyetlen közös:** egy pont intervalluma pontosan akkor marad változatlan a lépésnél, ha a pont
a fénykúpon van; és a fénykúp pontjai a fénykúpon maradnak. -/
theorem feny (hl : 0 < l) : (I (lepes l p) = I p ↔ I p = 0) ∧ (I p = 0 ↔ I (lepes l p) = 0) := by
  rw [elojel hl]; constructor <;> constructor <;> intro h <;> linarith

/-! ### A fémes szabály: honnan jön a lépés, és mekkora a boost sebessége -/

/-- A fémes szabály nagyobbik gyöke. -/
noncomputable def gyok (a : ℝ) : ℝ := (a + √(a ^ 2 + 4)) / 2

lemma gyok_poz (a : ℝ) : 0 < gyok a := by
  have h : |a| < √(a ^ 2 + 4) := by rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  have := neg_abs_le a
  unfold gyok; linarith

lemma gyok_sq (a : ℝ) : gyok a ^ 2 = a * gyok a + 1 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 4 by positivity)
  unfold gyok; linear_combination h / 4

/-- A sor állapotának (x(n+1), x(n)) képe a téridő síkján. -/
noncomputable def kep (a x y : ℝ) : ℝ × ℝ :=
  (((x + y / gyok a) + (x - gyok a * y)) / 2, ((x + y / gyok a) - (x - gyok a * y)) / 2)

/-- **A sor lépése maga a szerepcserés lépés,** és a sor invariánsa maga az intervallum. -/
theorem sor_lepes (a x y : ℝ) : kep a (a * x + y) x = lepes (gyok a) (kep a x y) ∧
    I (kep a x y) = x ^ 2 - a * x * y - y ^ 2 := by
  have p := gyok_poz a
  have h := gyok_sq a
  have k : 1 / gyok a = gyok a - a := by field_simp; linear_combination -h
  have d : ∀ z, z / gyok a = z * (gyok a - a) := fun z => by rw [← k]; ring
  constructor
  · refine Prod.ext ?_ ?_
    · simp only [kep, lepes, f, g, d]
      linear_combination (-y) * h
    · simp only [kep, lepes, f, g, d]
      linear_combination (0) * h
  · simp only [I, kep, d]
    linear_combination (-(y ^ 2)) * h

/-- **A boost sebessége a fényóra sebessége:** tanh(ln λ) = a/√(a²+4). -/
theorem sebesseg (a : ℝ) : tanh (log (gyok a)) = a / √(a ^ 2 + 4) := by
  have p := gyok_poz a
  have h := gyok_sq a
  have r : 0 < √(a ^ 2 + 4) := sqrt_pos.2 (by positivity)
  have e : √(a ^ 2 + 4) = 2 * gyok a - a := by unfold gyok; ring
  rw [tanh_eq_sinh_div_cosh, sinh_log p, cosh_log p, div_eq_div_iff (by positivity) r.ne', e]
  field_simp
  linear_combination 2 * gyok a * h

/-- A sebesség négyzete a két pontszám hányadosa a tóruszon: a²/(a²+4). -/
theorem sebesseg_pontok {a : ℤ} (ha : 1 ≤ a) : tanh (log (gyok a)) ^ 2 =
    (Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep a)^[2] v = v} : ℝ) /
      Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep a)^[2] v = -v} := by
  obtain ⟨h1, h2, -⟩ := TerfogatPontok.femes ha
  have h1' : (Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep a)^[2] v = v} : ℝ) = (a : ℝ) ^ 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
  have h2' : (Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep a)^[2] v = -v} : ℝ) = (a : ℝ) ^ 2 + 4 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h2
  rw [h1', h2', sebesseg, div_pow, sq_sqrt (by positivity)]

/-- **A lánc:** egész a ≥ 1 szabálynál és k ≥ 1 szorzónál, ha az első kimaradó szám a 7, akkor a szabály a
Fibonacci-szabály, a szorzó a kettő, a lépés az ln φ rapiditású boost és a szerepcsere, és a boost sebességének
négyzete 1/5. Az 1/5 sebességnégyzet megfordítva is csak a = 1-nél áll. -/
theorem lanc {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (HetesMaximum.Elso (HetesMaximum.Piller a k) 7 →
      a = 1 ∧ k = 2 ∧ (∀ p, lepes (gyok a) p = csere (boost (log goldenRatio) p)) ∧
      tanh (log (gyok a)) ^ 2 = 1 / 5) ∧
    (tanh (log (gyok a)) ^ 2 = 1 / 5 ↔ a = 1) := by
  have s : tanh (log (gyok a)) ^ 2 = (a : ℝ) ^ 2 / ((a : ℝ) ^ 2 + 4) := by
    rw [sebesseg, div_pow, sq_sqrt (by positivity)]
  have e : tanh (log (gyok a)) ^ 2 = 1 / 5 ↔ a = 1 := by
    rw [s, div_eq_div_iff (by positivity) (by norm_num)]
    constructor
    · intro h
      have : (a : ℝ) ^ 2 = 1 := by linarith
      have : a ^ 2 = 1 := by exact_mod_cast this
      nlinarith
    · rintro rfl; norm_num
  refine ⟨fun h => ?_, e⟩
  obtain ⟨rfl, rfl⟩ := (HetesMaximum.hetes ha hk).1 h
  have g : gyok ((1 : ℕ) : ℝ) = goldenRatio := by unfold gyok goldenRatio; norm_num
  exact ⟨rfl, rfl, fun p => by rw [boost_es_csere (gyok_poz _), g], e.2 rfl⟩

end SzerepCsere

#print axioms SzerepCsere.boost_es_csere
#print axioms SzerepCsere.elojel
#print axioms SzerepCsere.ket_lepes
#print axioms SzerepCsere.feny
#print axioms SzerepCsere.sor_lepes
#print axioms SzerepCsere.sebesseg
#print axioms SzerepCsere.sebesseg_pontok
#print axioms SzerepCsere.lanc
