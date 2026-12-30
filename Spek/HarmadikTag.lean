/-
  HarmadikTag.lean
  Elég, hogy az x₃ tag nem nulla: a „nem marad korlátos” feltétel helyett egyetlen helyi feltétel. (2026-12-30)

  A `Kor.lean` 2. elve azt is felteszi, hogy a sor túlnő minden határon. Itt az derül ki, hogy ehelyett elég ennyi:
  x₃ ≠ 0. A korlátlanság ekkor már következmény, és a többi elv mellett a két feltétel ugyanaz.

    * `harmadik`       : ha x₀ = 0, x₁ = d és x₂ - x₀ = d, akkor x₃ = (1 + B)·d;
    * `harmadik_nulla` : B = 1 vagy B = -1 mellett x₃ = 0 pontosan akkor, ha B = -1 (a hatos kör);
    * `helyi`          : x₃ ≠ 0-ból A = 1, B = 1, és a sor d-vel mérve a Fibonacci-sor, mindkét irányban;
    * `nem_korlatos`   : ezért a sor túlnő minden határon;
    * `ugyanaz`        : a többi elv mellett „nem marad korlátos” ⇔ x₃ ≠ 0;
    * `harom_ertek`    : az A és a B kiválasztásához elég, hogy x₃/d és x₋₁/d egész;
    * `arany_vissza`   : visszafelé haladva xₙ₊₁/xₙ → -1/φ (a `Kor.oda` csak az előre vett határértéket mondja ki).

  A tétel és a kézi bizonyítás: Dotti (ChatGPT). Az elvek: Molnár Gábor. A gépi bizonyítás: Opus (Claude, Anthropic).
-/
import Spek.PillerSzam

namespace HarmadikTag

open Mertekegyseg PillerSzam

/-- **A harmadik tag:** x₃ = (1 + B)·d. -/
theorem harmadik {d A B : ℝ} (hd : d ≠ 0) {x : ℤ → ℝ} (hx : Ketiranyu A B x) (h0 : x 0 = 0) (h1 : x 1 = d)
    (hk : x 2 - x 0 = d) : A = 1 ∧ x 3 = (1 + B) * d := by
  have e2 := hx 0; have e3 := hx 1
  norm_num at e2 e3
  have h2 : x 2 = d := by rw [h0] at hk; linarith
  have hA : A = 1 := mul_right_cancel₀ hd (by rw [h2, h1, h0] at e2; linarith)
  exact ⟨hA, by rw [e3, h2, h1, hA]; ring⟩

/-- B = 1 vagy B = -1 mellett a harmadik tag pontosan a hatos körben nulla. -/
theorem harmadik_nulla {d A B : ℝ} (hd : d ≠ 0) {x : ℤ → ℝ} (hx : Ketiranyu A B x) (h0 : x 0 = 0) (h1 : x 1 = d)
    (hk : x 2 - x 0 = d) : x 3 = 0 ↔ B = -1 := by
  rw [(harmadik hd hx h0 h1 hk).2, mul_eq_zero, or_iff_left hd]
  constructor <;> intro h <;> linarith

/-- A Fibonacci-sor túlnő minden határon. -/
theorem fib_korlatlan {d : ℝ} (hd : 0 < d) {x : ℤ → ℝ} (hf : ∀ n : ℕ, x n / d = Nat.fib n) :
    ¬∃ M, ∀ n, |x n| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M / d)
  have a := hM ((n + 5 : ℕ) : ℤ)
  have b : x ((n + 5 : ℕ) : ℤ) = Nat.fib (n + 5) * d := (div_eq_iff hd.ne').mp (hf (n + 5))
  have c : ((n + 5 : ℕ) : ℝ) ≤ (Nat.fib (n + 5) : ℝ) := by exact_mod_cast Nat.le_fib_self (by omega)
  have e : M < n * d := (div_lt_iff₀ hd).mp hn
  have f : (n : ℝ) * d ≤ Nat.fib (n + 5) * d := by
    apply mul_le_mul_of_nonneg_right _ hd.le
    push_cast at c; linarith
  rw [b] at a
  have := le_abs_self ((Nat.fib (n + 5) : ℝ) * d)
  linarith

/-- **Dotti tétele:** a korlátlanság helyett elég, hogy az x₃ tag nem nulla. -/
theorem helyi {G : AddSubgroup ℝ} {d A B : ℝ} (h : Legkisebb G d) {x : ℤ → ℝ} (hx : Ketiranyu A B x)
    (h0 : x 0 = 0) (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) (hk : x 2 - x 0 = d) (h3 : x 3 ≠ 0) :
    A = 1 ∧ B = 1 ∧ (∀ n : ℕ, x n / d = Nat.fib n ∧ x (-n) / d = (-1) ^ (n + 1) * Nat.fib n) ∧
      ¬∃ M, ∀ n, |x n| ≤ M := by
  have hd := h.1.2
  have hA := (harmadik hd.ne' hx h0 h1 hk).1
  have hB : B = 1 := (egyutthatok h hx h0 h1 hG).2.resolve_right fun b =>
    h3 ((harmadik_nulla hd.ne' hx h0 h1 hk).mpr b)
  subst hA hB
  have hn : ¬∃ M, ∀ n, |x n| ≤ M := by
    apply fib_korlatlan hd
    have f : ∀ n : ℕ, x n = Nat.fib n * d ∧ x (n + 1) = Nat.fib (n + 1) * d := by
      intro n
      induction n with
      | zero => simp [h0, h1]
      | succ n ih =>
        refine ⟨by push_cast; exact ih.2, ?_⟩
        have := hx n
        push_cast
        rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, this, ih.1, ih.2, Nat.fib_add_two]; push_cast; ring
    intro n
    exact (div_eq_iff hd.ne').mpr (f n).1
  exact ⟨rfl, rfl, (PillerSzam.fibonacci h hx h0 h1 hG hk hn).2.2, hn⟩

/-- **A két feltétel ugyanaz:** a többi elv mellett a sor pontosan akkor nő túl minden határon, ha x₃ ≠ 0. -/
theorem ugyanaz {G : AddSubgroup ℝ} {d A B : ℝ} (h : Legkisebb G d) {x : ℤ → ℝ} (hx : Ketiranyu A B x)
    (h0 : x 0 = 0) (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) (hk : x 2 - x 0 = d) :
    (¬∃ M, ∀ n, |x n| ≤ M) ↔ x 3 ≠ 0 := by
  constructor
  · intro hn h3
    have hA := (harmadik h.1.2.ne' hx h0 h1 hk).1
    have hB := (harmadik_nulla h.1.2.ne' hx h0 h1 hk).mp h3
    subst hA hB
    exact hn (hatos_korlat hx)
  · intro h3; exact (helyi h hx h0 h1 hG hk h3).2.2.2

/-- **Három érték elég:** ha x₃/d és x₋₁/d egész, és x₃ ≠ 0, akkor A = B = 1. A többi tag egész volta következmény. -/
theorem harom_ertek {d A B : ℝ} (hd : d ≠ 0) {x : ℤ → ℝ} (hx : Ketiranyu A B x) (h0 : x 0 = 0) (h1 : x 1 = d)
    (hk : x 2 - x 0 = d) {p q : ℤ} (hp : x 3 = p * d) (hq : x (-1) = q * d) (h3 : x 3 ≠ 0) : A = 1 ∧ B = 1 := by
  obtain ⟨hA, e3⟩ := harmadik hd hx h0 h1 hk
  have hB : B = ((p - 1 : ℤ) : ℝ) := by
    push_cast; exact mul_right_cancel₀ hd (by rw [hp] at e3; linarith)
  have e1 := hx (-1)
  norm_num at e1
  rw [h1, h0, hq] at e1
  have u : (p - 1) * q = 1 := by
    have : B * q = 1 := mul_right_cancel₀ hd (by linarith)
    rw [hB] at this; exact_mod_cast this
  refine ⟨hA, ?_⟩
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ u) with k | k
  · rw [hB, k]; norm_num
  · exact absurd ((harmadik_nulla hd hx h0 h1 hk).mpr (by rw [hB, k]; norm_num)) h3

/-! ### A visszafelé vett arány -/

open Filter Topology in
/-- **Visszafelé haladva** a szomszédos tagok aránya a -1/φ-hez tart. -/
theorem arany_vissza {G : AddSubgroup ℝ} {d A B : ℝ} (h : Legkisebb G d) {x : ℤ → ℝ} (hx : Ketiranyu A B x)
    (h0 : x 0 = 0) (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) (hk : x 2 - x 0 = d) (hn : ¬∃ M, ∀ n, |x n| ≤ M) :
    Tendsto (fun n : ℤ => x (n + 1) / x n) atBot (𝓝 (-Real.goldenRatio⁻¹)) := by
  have hd := h.1.2.ne'
  have hf := (PillerSzam.fibonacci h hx h0 h1 hG hk hn).2.2
  have e : ∀ n : ℕ, x (-(n : ℤ)) = (-1) ^ (n + 1) * Nat.fib n * d := fun n => (div_eq_iff hd).mp (hf n).2
  have k : ∀ n : ℕ, x (-((n + 1 : ℕ) : ℤ) + 1) / x (-((n + 1 : ℕ) : ℤ)) = -((Nat.fib n : ℝ) / Nat.fib (n + 1)) := by
    intro n
    have p : (Nat.fib (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr n.succ_pos).ne'
    have s : ((-1 : ℝ)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, e, e, pow_succ (-1 : ℝ) (n + 1)]
    field_simp
  have l : Tendsto (fun n : ℕ => x (-(n : ℤ) + 1) / x (-(n : ℤ))) atTop (𝓝 (-Real.goldenRatio⁻¹)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine Tendsto.congr (fun n => (k n).symm) ?_
    have := tendsto_fib_div_fib_succ_atTop.neg
    rwa [← Real.inv_goldenRatio] at this
  have t : Tendsto (fun n : ℤ => (-n).toNat) atBot atTop := by
    refine tendsto_atTop.mpr fun b => (eventually_le_atBot (-(b : ℤ))).mono fun n hn => ?_
    omega
  refine (l.comp t).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with n hn
  have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
  simp only [Function.comp, this]

end HarmadikTag

#print axioms HarmadikTag.harmadik
#print axioms HarmadikTag.harmadik_nulla
#print axioms HarmadikTag.helyi
#print axioms HarmadikTag.ugyanaz
#print axioms HarmadikTag.harom_ertek
#print axioms HarmadikTag.arany_vissza
