/-
A fizikai paritások és a szerepcsere.
A kérés, hogy a fizikai paritások benne legyenek, a diagram és a két irány: Molnár Gábor. A szerepcsere-lánc ötlete:
ChatGPT (6-os modell, OpenAI), vele beszélgetve. Kimondás és formalizálás: Opus (Claude, Anthropic), 2026. december 27.

(t, x) sík, c = 1. P: x ↦ −x (térparitás), T: t ↦ −t (időtükrözés), PT: mindkettő. Töltés nincs a modellben.
-/
import Spek.SzerepCsere

namespace Paritas

open Real SzerepCsere
set_option autoImplicit false

/-- Térparitás. -/
def P (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
/-- Időtükrözés. -/
def T (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

variable {l : ℝ} (p : ℝ × ℝ)

/-- **A fizikai paritások megőrzik a téridő-távolságot, a szerepcsere megfordítja az előjelét.** -/
theorem tavolsag : I (P p) = I p ∧ I (T p) = I p ∧ I (-p) = I p ∧ I (csere p) = -I p := by
  refine ⟨?_, ?_, ?_, csere_I⟩ <;> simp only [I, P, T, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- **A térparitás a két fényirányt cseréli fel.** A szerepcsere az egyiket meghagyja, a másiknak az előjelét váltja. -/
theorem iranyok : (f (P p) = g p ∧ g (P p) = f p) ∧ (f (T p) = -g p ∧ g (T p) = -f p) ∧
    (f (-p) = -f p ∧ g (-p) = -g p) ∧ (f (csere p) = f p ∧ g (csere p) = -g p) := by
  simp only [f, g, P, T, csere, Prod.fst_neg, Prod.snd_neg]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-- **A csere és a paritás együtt negyed kör:** kétszer egymás után épp a PT. -/
theorem negyed : csere (P (csere (P p))) = -p ∧ T p = -P p ∧ P (P p) = p ∧ csere (csere p) = p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [csere, P, T]

/-- A visszafelé lépés: az egyik fényirány 1/λ-szoros, a másik −λ-szoros. -/
noncomputable def vissza (l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((f p / l - l * g p) / 2, (f p / l + l * g p) / 2)

theorem vissza_lepes (hl : 0 < l) : vissza l (lepes l p) = p ∧ lepes l (vissza l p) = p := by
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [vissza, lepes, f, g] <;> field_simp <;> ring

/-- **A paritás megfordítja a lépést:** tükörben nézve az előre lépés visszafelé lépés, egy PT-vel.
A két irány tehát éppen az, amit a fizikai paritás felcserél. Az időtükrözésnél ugyanígy. -/
theorem paritas_visszafele : P (lepes l (P p)) = -vissza l p ∧ T (lepes l (T p)) = -vissza l p := by
  constructor <;> refine Prod.ext ?_ ?_ <;>
    simp only [P, T, lepes, vissza, f, g, Prod.fst_neg, Prod.snd_neg] <;> ring

/-! ### Az egész rácson -/

lemma inv_gyok (a : ℝ) : 1 / gyok a = gyok a - a := by
  have p := gyok_poz a
  have h := gyok_sq a
  field_simp; linear_combination -h

/-- **A fizikai paritások az egész számpárokat egész számpárokba viszik:** P: (x, y) ↦ (x − ay, −y), PT: (−x, −y). -/
theorem racs (a x y : ℝ) : P (kep a x y) = kep a (x - a * y) (-y) ∧ -kep a x y = kep a (-x) (-y) := by
  have d : ∀ z, z / gyok a = z * (gyok a - a) := fun z => by rw [← inv_gyok]; ring
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [P, kep, d, Prod.fst_neg, Prod.snd_neg] <;> ring

lemma nem_negyzet {a : ℤ} (ha : 1 ≤ a) : ¬ IsSquare (a ^ 2 + 4) := by
  rintro ⟨r, hr⟩
  have h : |r| * |r| = a ^ 2 + 4 := by rw [abs_mul_abs_self, hr]
  have h0 := abs_nonneg r
  have h1 : a < |r| := by nlinarith
  rcases (show |r| = a + 1 ∨ a + 2 ≤ |r| by omega) with e | e
  · rw [e] at h; have : 2 * a = 3 := by linarith
    omega
  · nlinarith

lemma irr {a : ℤ} (ha : 1 ≤ a) : Irrational √((a : ℝ) ^ 2 + 4) := by
  have := irrational_sqrt_intCast_iff_of_nonneg (z := a ^ 2 + 4) (by positivity) |>.2 (nem_negyzet ha)
  push_cast at this; exact this

/-- A második koordináta kiolvasása a képből. -/
lemma masodik (a x y : ℝ) : f (kep a x y) - g (kep a x y) = √(a ^ 2 + 4) * y := by
  have d : ∀ z, z / gyok a = z * (gyok a - a) := fun z => by rw [← inv_gyok]; ring
  have e : √(a ^ 2 + 4) = 2 * gyok a - a := by unfold gyok; ring
  simp only [f, g, kep, d]; rw [e]; ring

/-- **Egész csak a kettő együtt.** Sem a boost, sem a szerepcsere nem viszi az (1, 0) egész párt egész párba;
a kettő egymás után, vagyis a lépés, minden egész párt egész párba visz. -/
theorem csak_egyutt {a : ℤ} (ha : 1 ≤ a) :
    (¬ ∃ x y : ℤ, boost (log (gyok a)) (kep a 1 0) = kep a x y) ∧
    (¬ ∃ x y : ℤ, csere (kep a 1 0) = kep a x y) ∧
    (∀ x y : ℤ, lepes (gyok a) (kep a x y) = kep a ((a * x + y : ℤ) : ℝ) (x : ℝ)) := by
  have hl := gyok_poz (a : ℝ)
  have ir := irr ha
  have a0 : a ≠ 0 := by omega
  have k0 : f (kep (a : ℝ) 1 0) = 1 ∧ g (kep (a : ℝ) 1 0) = 1 := by simp only [f, g, kep]; constructor <;> ring
  refine ⟨?_, ?_, fun x y => ?_⟩
  · rintro ⟨x, y, h⟩
    have m := masodik (a : ℝ) x y
    rw [← h] at m
    have e : f (boost (log (gyok a)) (kep a 1 0)) - g (boost (log (gyok a)) (kep a 1 0)) = a := by
      have b1 : f (boost (log (gyok a)) (kep a 1 0)) = (cosh (log (gyok a)) + sinh (log (gyok a))) * f (kep a 1 0) := by
        simp only [f, boost]; ring
      have b2 : g (boost (log (gyok a)) (kep a 1 0)) = (cosh (log (gyok a)) - sinh (log (gyok a))) * g (kep a 1 0) := by
        simp only [g, boost]; ring
      rw [b1, b2, k0.1, k0.2, cosh_log hl, sinh_log hl]
      have := inv_gyok (a : ℝ); rw [one_div] at this; rw [this]; ring
    rw [e] at m
    exact (ir.mul_intCast (m := y) (by rintro rfl; simp at m; exact a0 m)).ne_int a m.symm
  · rintro ⟨x, y, h⟩
    have m := masodik (a : ℝ) x y
    rw [← h, (iranyok _).2.2.2.1, (iranyok _).2.2.2.2, k0.1, k0.2] at m
    have m : (2 : ℝ) = √((a : ℝ) ^ 2 + 4) * y := by linarith
    exact (ir.mul_intCast (m := y) (by rintro rfl; simp at m)).ne_int 2 (by push_cast; exact m.symm)
  · have := (sor_lepes (a : ℝ) x y).1
    push_cast; exact this.symm

/-- **Mit számol a másik darabszám?** Azokat a tóruszpontokat, amelyek 2n lépés után a saját PT-tükörképükbe jutnak:
W(n) + 4, míg az önmagukba visszatérők száma W(n); a hányados tanh²(n·ln φ). -/
theorem pt_pontok {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep 1)^[2 * n] v = v} : ℤ) = EgeszTerfogat.w n ∧
    (Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep 1)^[2 * n] v = -v} : ℤ) = EgeszTerfogat.w n + 4 :=
  ⟨TerfogatPontok.visszater hn, TerfogatPontok.ellentett hn⟩

end Paritas

#print axioms Paritas.tavolsag
#print axioms Paritas.iranyok
#print axioms Paritas.negyed
#print axioms Paritas.vissza_lepes
#print axioms Paritas.paritas_visszafele
#print axioms Paritas.racs
#print axioms Paritas.csak_egyutt
#print axioms Paritas.pt_pontok
