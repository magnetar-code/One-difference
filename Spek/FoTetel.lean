/-
A főtétel: öt kérdés, egy válasz; és a nyolc művelet csoportja.
A kérdés (miért éppen ez a szabály), a diagram és a fizikai paritások kérése: Molnár Gábor. A három pillérsor és a
visszatérő pontok: Astra (ChatGPT, OpenAI). Kimondás, egybefoglalás és formalizálás: Opus (Claude, Anthropic),
2026. december 27.
-/
import Spek.Paritas
import Spek.HaromPiller

namespace FoTetel

open Real SzerepCsere
set_option autoImplicit false

/-- Az 1-nél nem kisebb fémes szabályok között a növekedés a legkisebb a = 1-nél, és csak ott φ. -/
lemma gyok_fi {a : ℕ} (ha : 1 ≤ a) : goldenRatio ≤ gyok a ∧ (gyok a = goldenRatio ↔ a = 1) := by
  have h := gyok_sq (a : ℝ)
  have p := gyok_poz (a : ℝ)
  have g := goldenRatio_sq
  have gp := goldenRatio_pos
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have le : goldenRatio ≤ gyok a := by
    by_contra c
    have c := not_le.1 c
    have g1 := one_lt_goldenRatio
    nlinarith [mul_pos (sub_pos.2 c) (by linarith : 0 < goldenRatio + gyok a - 1), mul_nonneg (sub_nonneg.2 a1) p.le]
  refine ⟨le, fun e => ?_, fun e => ?_⟩
  · rw [e] at h
    have : ((a : ℝ) - 1) * goldenRatio = 0 := by linear_combination g - h
    rcases mul_eq_zero.1 this with c | c
    · have : (a : ℝ) = 1 := by linarith
      exact_mod_cast this
    · exact absurd c gp.ne'
  · subst e; unfold gyok goldenRatio; norm_num

/-- **Főtétel (öt kérdés, egy válasz).** Az x(n+2) = a·x(n+1) + x(n), a ≥ 1 egész szabályokra a következők
ugyanazt jelentik: a szabály a Fibonacci-szabály; a növekedés a lehető legkisebb; két sorral az első kimaradó szám
lehet 7; három sorral lehet 9; két lépés után a tóruszon egyetlen pont tér vissza; a boost sebességének
négyzete 1/5. -/
theorem fotetel {a : ℕ} (ha : 1 ≤ a) : List.TFAE [
    a = 1,
    ∀ b : ℕ, 1 ≤ b → gyok a ≤ gyok b,
    ∃ k, 1 ≤ k ∧ HetesMaximum.Elso (HetesMaximum.Piller a k) 7,
    ∃ k l, 1 ≤ k ∧ 1 ≤ l ∧ HetesMaximum.Elso (HaromPiller.Piller3 a k l) 9,
    Nat.card {v : TerfogatPontok.T2 // (TerfogatPontok.lep a)^[2] v = v} = 1,
    tanh (log (gyok a)) ^ 2 = 1 / 5] := by
  have az : (1 : ℤ) ≤ a := by exact_mod_cast ha
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro rfl b hb
      rw [(gyok_fi le_rfl).2.2 rfl]; exact (gyok_fi hb).1
    · intro h
      have e := h 1 le_rfl
      rw [(gyok_fi le_rfl).2.2 rfl] at e
      exact (gyok_fi ha).2.1 (le_antisymm e (gyok_fi ha).1)
  tfae_have 1 ↔ 3 := by
    constructor
    · rintro rfl; exact ⟨2, by norm_num, (HetesMaximum.hetes le_rfl (by norm_num)).2 ⟨rfl, rfl⟩⟩
    · rintro ⟨k, hk, h⟩; exact ((HetesMaximum.hetes ha hk).1 h).1
  tfae_have 1 ↔ 4 := by
    constructor
    · rintro rfl
      exact ⟨2, 7, by norm_num, by norm_num,
        (HaromPiller.szokasos le_rfl (by norm_num) (by norm_num)).2.2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨k, l, hk, hl, h⟩; exact ((HaromPiller.szokasos ha hk hl).2.1 h).1
  tfae_have 1 ↔ 5 := by
    rw [(TerfogatPontok.femes az).2.2]; norm_num
  tfae_have 1 ↔ 6 := (lanc ha le_rfl).2.symm
  tfae_finish

/-! ### A nyolc művelet -/

open Paritas

/-- A nyolc művelet: 1, P, T, PT, és mindegyik a szerepcsere után. -/
def nyolc : Fin 8 → ℝ × ℝ → ℝ × ℝ :=
  ![fun p => p, P, T, fun p => -p, csere, fun p => P (csere p), fun p => T (csere p), fun p => -csere p]

/-- A szorzótábla: `tabla i j` a j-edik után az i-edik művelet. -/
def tabla : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5], ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 6, 5, 7, 0, 2, 1, 3], ![5, 7, 4, 6, 1, 3, 0, 2], ![6, 4, 7, 5, 2, 0, 3, 1], ![7, 5, 6, 4, 3, 1, 2, 0]]

/-- **A nyolc művelet zárt:** bármely kettő egymás után megint a nyolc egyike, mindegyiknek van közöttük
visszafordítója, mind különböző, és a csoport nem felcserélhető. -/
theorem csoport : (∀ i j p, nyolc i (nyolc j p) = nyolc (tabla i j) p) ∧ (∀ i, ∃ j, tabla i j = 0 ∧ tabla j i = 0) ∧
    Function.Injective nyolc ∧ tabla 1 4 ≠ tabla 4 1 := by
  refine ⟨fun i j p => ?_, by decide, fun i j h => ?_, by decide⟩
  · fin_cases i <;> fin_cases j <;> refine Prod.ext ?_ ?_ <;> simp [nyolc, tabla, P, T, csere]
  · have h1 := congrFun h (1, 2)
    revert h1
    fin_cases i <;> fin_cases j <;> simp [nyolc, P, T, csere, Prod.ext_iff] <;> norm_num

/-- **Fele-fele:** az 1, P, T, PT megőrzi a téridő-távolságot, a másik négy az előjelét fordítja meg. -/
theorem fele (p : ℝ × ℝ) : (∀ i : Fin 8, i < 4 → I (nyolc i p) = I p) ∧ (∀ i : Fin 8, 4 ≤ i → I (nyolc i p) = -I p) := by
  constructor <;> intro i hi <;> fin_cases i <;> simp [nyolc, P, T, csere, I] at hi ⊢

/-- **A két irányról, megszorítással:** a lépés tükörképe a visszafelé lépés PT-szerese; két lépésnél a PT kiesik,
ott a paritás pontosan megfordítja a lépést. -/
theorem ket_lepes_paritas {l : ℝ} (p : ℝ × ℝ) :
    P (lepes l (lepes l (P p))) = vissza l (vissza l p) ∧ T (lepes l (lepes l (T p))) = vissza l (vissza l p) := by
  constructor <;> refine Prod.ext ?_ ?_ <;>
    simp only [P, T, lepes, vissza, f, g] <;> ring

end FoTetel

#print axioms FoTetel.fotetel
#print axioms FoTetel.csoport
#print axioms FoTetel.fele
#print axioms FoTetel.ket_lepes_paritas
