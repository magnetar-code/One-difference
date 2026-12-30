/-
  MinuszEgy.lean
  „Én azt mondtam, hogy mínusz egy, és innen indulunk el.” (Molnár Gábor, 2026-12-29)

  Két irány, u és v (0 < v, 0 < u), a megmaradó s = √(uv). Mérjük mindkettőt a megmaradóval, ellentétes előjellel:
  α = −u/s, β = v/s.

    * `szorzat` : αβ = −1, mindig; ez csak a mértékegység;
    * `osszeg`  : α + β = −1 pontosan akkor, ha u − v = √(uv), vagyis ha a gerinc axiómája áll;
    * `fi`      : és pontosan akkor, ha α = −φ és β = 1/φ. A φ tehát következmény;
    * `kell_a_ketto` : a szorzat egymaga kevés (Pell: az összeg −2), az összeg egymaga is;
    * `sor`     : a mínuszos szabály, x(n+2) = −x(n+1) + x(n), 0, 1 kezdéssel a visszafelé olvasott Fibonacci-sor.

  A kiindulás és az axióma: Molnár Gábor. Az előjeles alak: Dotti (ChatGPT). A gépi bizonyítás, és hogy a szorzat csak
  normálás, az összeg az axióma: Opus (Claude, Anthropic). Az arány klasszikus (Eukleidész).
-/
import Mathlib

namespace MinuszEgy

open Real

theorem szorzat {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : (-u / √(u * v)) * (v / √(u * v)) = -1 := by
  have h : 0 < √(u * v) := sqrt_pos.mpr (mul_pos hu hv)
  have q : √(u * v) ^ 2 = u * v := sq_sqrt (mul_pos hu hv).le
  field_simp; rw [q]

theorem osszeg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : -u / √(u * v) + v / √(u * v) = -1 ↔ u - v = √(u * v) := by
  have h : 0 < √(u * v) := sqrt_pos.mpr (mul_pos hu hv)
  rw [← add_div, div_eq_iff h.ne']
  constructor <;> intro k <;> linarith

/-- Két ellentétes előjelű szám, amelynek az összege is, a szorzata is −1: csak a −φ és az 1/φ. -/
theorem egyetlen {α β : ℝ} (hα : α < 0) (hβ : 0 < β) : (α * β = -1 ∧ α + β = -1) ↔ α = -goldenRatio ∧ β = goldenRatio⁻¹ := by
  have p := goldenRatio_pos
  have g := goldenRatio_sq
  have i : goldenRatio⁻¹ = goldenRatio - 1 := inv_eq_of_mul_eq_one_right (by linear_combination g)
  rw [i]
  constructor
  · rintro ⟨h1, h2⟩
    have b : β = -1 - α := by linarith
    subst b
    have : (α + goldenRatio) * (α + 1 - goldenRatio) = 0 := by linear_combination -h1 - g
    rcases mul_eq_zero.mp this with k | k
    · exact ⟨by linarith, by linarith⟩
    · have := one_lt_goldenRatio; linarith
  · rintro ⟨rfl, rfl⟩; exact ⟨by linear_combination -g, by ring⟩

/-- **A φ a következmény:** a megmaradóval mérve az összeg pontosan akkor −1, ha a két irány −φ és 1/φ. -/
theorem fi {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    -u / √(u * v) + v / √(u * v) = -1 ↔ -u / √(u * v) = -goldenRatio ∧ v / √(u * v) = goldenRatio⁻¹ := by
  have h : 0 < √(u * v) := sqrt_pos.mpr (mul_pos hu hv)
  rw [← egyetlen (div_neg_of_neg_of_pos (by linarith) h) (div_pos hv h)]
  exact ⟨fun k => ⟨szorzat hu hv, k⟩, fun k => k.2⟩

/-- A két feltétel egyike magában kevés: a Pell-irányok szorzata −1, az összegük −2; a −2 és az 1 összege −1, a szorzatuk −2. -/
theorem kell_a_ketto : (-(1 + √2)) * (√2 - 1) = -1 ∧ -(1 + √2) + (√2 - 1) = -2 ∧ (-2 : ℝ) + 1 = -1 ∧ (-2 : ℝ) * 1 = -2 := by
  have : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  exact ⟨by linear_combination -this, by ring, by norm_num, by norm_num⟩

/-- A mínuszos szabály sora: 0, 1, −1, 2, −3, 5, −8, … = (−1)ⁿ⁺¹F(n), a visszafelé olvasott Fibonacci-sor. -/
theorem sor {x : ℕ → ℤ} (h0 : x 0 = 0) (h1 : x 1 = 1) (h : ∀ n, x (n + 2) = -x (n + 1) + x n) (n : ℕ) :
    x n = (-1) ^ (n + 1) * Nat.fib n := by
  have : x n = (-1) ^ (n + 1) * Nat.fib n ∧ x (n + 1) = (-1) ^ (n + 2) * Nat.fib (n + 1) := by
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [h, ih.1, ih.2, Nat.fib_add_two]; push_cast; ring
  exact this.1

end MinuszEgy

#print axioms MinuszEgy.szorzat
#print axioms MinuszEgy.osszeg
#print axioms MinuszEgy.egyetlen
#print axioms MinuszEgy.fi
#print axioms MinuszEgy.kell_a_ketto
#print axioms MinuszEgy.sor
