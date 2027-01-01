/-
  Kenyszer.lean — Molnár Gábor és Opus (Claude Opus 5.5), 2026-12-14
  A fő írás két bekezdésének formális bizonyítása (Lean 4 + Mathlib):

  I.  „Mennyire kényszerített” (H1): ha a fordulaton a szögkiosztás egyenletes,
      θ(v) = 360°·(v − A)/(B − A), és L(n), illetve 2F(n) szöge a leszállás két
      lépésaránya, akkor n ≥ 4-re A = F(n+1) és B = F(n+2).
      Az indexek eltolva: n = k + 4, így nincs kivonás a természetes számokban.
      L(n) = F(n−1) + F(n+1).

  II. „A szög és az időtengely” (P4): H(v) a kimaradó számok száma 1 és v között
      (sem Fibonacci-szám, sem kétszerese). n ≥ 3-ra (n = k + 3)
      H(L(n)) = H(2F(n)) + F(n−3), és a szögkülönbség 360°·F(n−3)/F(n).

  Nincs formalizálva: ChatGPT ellenpéldája arra, hogy az egyenletes
  szögkiosztást a két kitüntetett szög nem kényszeríti ki.
-/
import Mathlib

open Nat

namespace Kenyszer

/-! ## I. Feltételes egyértelműség (H1) -/

/-- A Fibonacci-sor tagjai két egymás utáni tagból kifejezve (valós számokként). -/
lemma fib_lin (k : ℕ) :
    (fib (k+3) : ℝ) = fib (k+1) + fib (k+2) ∧
    (fib (k+4) : ℝ) = fib (k+1) + 2 * fib (k+2) ∧
    (fib (k+5) : ℝ) = 2 * fib (k+1) + 3 * fib (k+2) ∧
    (fib (k+6) : ℝ) = 3 * fib (k+1) + 5 * fib (k+2) := by
  have h3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
  have h4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
  have h5 : fib (k+5) = fib (k+3) + fib (k+4) := fib_add_two
  have h6 : fib (k+6) = fib (k+4) + fib (k+5) := fib_add_two
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast [h6, h5, h4, h3] <;> ring

/-- **Feltételes egyértelműség.** n = k + 4. Ha A < B, és az egyenletes szögkiosztásban
  L(n) = F(n−1) + F(n+1) szöge 360°·F(n−1)/F(n), 2F(n) szöge 360°·F(n−2)/F(n),
  akkor a fordulat [F(n+1), F(n+2)). -/
theorem kenyszer (k : ℕ) (A B : ℝ) (hAB : A < B)
    (hL : 360 * (((fib (k+3) : ℝ) + fib (k+5)) - A) / (B - A)
          = 360 * (fib (k+3) : ℝ) / fib (k+4))
    (h2F : 360 * (2 * (fib (k+4) : ℝ) - A) / (B - A)
          = 360 * (fib (k+2) : ℝ) / fib (k+4)) :
    A = fib (k+5) ∧ B = fib (k+6) := by
  obtain ⟨e3, e4, e5, e6⟩ := fib_lin k
  set x : ℝ := ((fib (k+1) : ℕ) : ℝ) with hx
  set y : ℝ := ((fib (k+2) : ℕ) : ℝ) with hy
  have hx0 : 0 < x := by rw [hx]; exact_mod_cast fib_pos.mpr (by omega)
  have hy0 : 0 < y := by rw [hy]; exact_mod_cast fib_pos.mpr (by omega)
  have hBA : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
  have hF : (fib (k+4) : ℝ) ≠ 0 := by rw [e4]; positivity
  rw [div_eq_div_iff hBA hF] at hL h2F
  rw [e3, e4, e5] at hL
  rw [e4] at h2F
  -- a két egyenlet különbsége: x·((x + 2y) − (B − A)) = 0
  have hd : x * ((x + 2 * y) - (B - A)) = 0 := by linear_combination (hL - h2F) / 360
  have hlen : B - A = x + 2 * y := by
    rcases mul_eq_zero.mp hd with h | h
    · exact absurd h hx0.ne'
    · linarith
  -- az első egyenletből a fordulat kezdete
  have hpos : (x + 2 * y) ≠ 0 := by positivity
  have hA' : (3 * x + 4 * y - A - (x + y)) * (x + 2 * y) = 0 := by
    rw [hlen] at hL; linear_combination hL / 360
  have hA : A = 2 * x + 3 * y := by
    rcases mul_eq_zero.mp hA' with h | h
    · linarith
    · exact absurd h hpos
  refine ⟨by rw [e5, hA], by rw [e6]; linarith⟩

/-! ## II. A szög és az időtengely (P4) -/

/-- Kizárt szám: Fibonacci-szám vagy egy Fibonacci-szám kétszerese. -/
def Kizart (u : ℕ) : Prop := ∃ j, u = fib j ∨ u = 2 * fib j

open Classical in
/-- Az időtengely magassága: a kimaradó számok száma 1 és v között. -/
noncomputable def H (v : ℕ) : ℕ := ((Finset.Icc 1 v).filter (fun u => ¬ Kizart u)).card

/-- Ha fib a < u < fib (a+1), akkor u nem Fibonacci-szám. -/
lemma not_fib_between {a u : ℕ} (h1 : fib a < u) (h2 : u < fib (a+1)) (j : ℕ) :
    u ≠ fib j := by
  intro hu
  rcases le_or_gt j a with hj | hj
  · have := fib_mono hj; omega
  · have := fib_mono (show a + 1 ≤ j by omega); omega

/-- n = k + 3. A (2F(n), L(n)] szakaszban minden szám kimaradó szám. -/
lemma kimarado_szakasz (k u : ℕ) (h1 : 2 * fib (k+3) < u)
    (h2 : u ≤ fib (k+2) + fib (k+4)) : ¬ Kizart u := by
  have f4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
  have f5 : fib (k+5) = fib (k+3) + fib (k+4) := fib_add_two
  have f3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
  have p1 : 0 < fib (k+1) := fib_pos.mpr (by omega)
  have p2 : 0 < fib (k+2) := fib_pos.mpr (by omega)
  have f5' : fib (k+4+1) = fib (k+5) := rfl
  rintro ⟨j, hj | hj⟩
  · -- fib (k+4) < u < fib (k+5)
    exact not_fib_between (a := k+4) (by omega) (by omega) j hj
  · -- 2·fib (k+3) < u < 2·fib (k+4), és u = 2·fib j
    rcases le_or_gt j (k+3) with hjk | hjk
    · have := fib_mono hjk; omega
    · have := fib_mono (show k + 4 ≤ j by omega); omega

open Classical in
/-- **A szög és az időtengely.** n = k + 3: H(L(n)) = H(2F(n)) + F(n−3),
  ahol L(n) = F(n−1) + F(n+1). -/
theorem H_lucas_kettozes (k : ℕ) :
    H (fib (k+2) + fib (k+4)) = H (2 * fib (k+3)) + fib k := by
  have f2 : fib (k+2) = fib k + fib (k+1) := fib_add_two
  have f3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
  have f4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
  have p3 : 0 < fib (k+3) := fib_pos.mpr (by omega)
  set a := 2 * fib (k+3) with ha
  set b := fib (k+2) + fib (k+4) with hb
  have hab : a ≤ b := by omega
  have hba : b - a = fib k := by omega
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext u; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hu hu'
    omega
  have hall : (Finset.Ioc a b).filter (fun u => ¬ Kizart u) = Finset.Ioc a b := by
    apply Finset.filter_true_of_mem
    intro u hu
    simp only [Finset.mem_Ioc] at hu
    exact kimarado_szakasz k u hu.1 hu.2
  unfold H
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), hall, Nat.card_Ioc, hba]

/-- A szögkülönbség: θ(v) = 360°·(v − F(n+1))/F(n) mellett
  θ(L(n)) − θ(2F(n)) = 360°·(H(L(n)) − H(2F(n)))/F(n) = 360°·F(n−3)/F(n). -/
theorem szog_idotengely (k : ℕ) :
    360 * (((fib (k+2) + fib (k+4) : ℕ) : ℝ) - fib (k+4)) / fib (k+3)
      - 360 * (((2 * fib (k+3) : ℕ) : ℝ) - fib (k+4)) / fib (k+3)
    = 360 * (((H (fib (k+2) + fib (k+4)) : ℝ)) - H (2 * fib (k+3))) / fib (k+3) ∧
    360 * (((H (fib (k+2) + fib (k+4)) : ℝ)) - H (2 * fib (k+3))) / fib (k+3)
    = 360 * (fib k : ℝ) / fib (k+3) := by
  have hH := H_lucas_kettozes k
  have f2 : fib (k+2) = fib k + fib (k+1) := fib_add_two
  have f3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
  have f4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
  have hHr : (H (fib (k+2) + fib (k+4)) : ℝ) = H (2 * fib (k+3)) + fib k := by
    exact_mod_cast hH
  have hL : ((fib (k+2) + fib (k+4) : ℕ) : ℝ) = 2 * (fib (k+3) : ℝ) + fib k := by
    have : fib (k+2) + fib (k+4) = 2 * fib (k+3) + fib k := by omega
    rw [this]; push_cast; ring
  constructor
  · rw [hHr, hL]; push_cast; ring
  · rw [hHr]; ring

end Kenyszer

/-! Axióma-ellenőrzés -/
#print axioms Kenyszer.kenyszer
#print axioms Kenyszer.H_lucas_kettozes
#print axioms Kenyszer.szog_idotengely
