import Mathlib
/-! Visszafejtés: a Kerr-lyuk két horizontjának entrópiájából a tömeg és a perdület nagysága.
Az állítás ötlete: Dotti (OpenAI). Gépi bizonyítás: Opus (Claude, Anthropic). 2026-12-27.
Bemenet: S± = 2π(M² ± √(M⁴ − J²)) (G = c = ħ = k_B = 1). -/
namespace Visszafejtes
open Real

noncomputable def Sp (M J : ℝ) : ℝ := 2 * π * (M ^ 2 + √(M ^ 4 - J ^ 2))
noncomputable def Sm (M J : ℝ) : ℝ := 2 * π * (M ^ 2 - √(M ^ 4 - J ^ 2))

/-- Az összeg a tömeget adja. -/
theorem osszeg (M J : ℝ) : Sp M J + Sm M J = 4 * π * M ^ 2 := by unfold Sp Sm; ring

/-- A szorzat a perdületet adja. -/
theorem szorzat {M J : ℝ} (h : J ^ 2 ≤ M ^ 4) : Sp M J * Sm M J = (2 * π * J) ^ 2 := by
  have := Real.sq_sqrt (sub_nonneg.2 h)
  unfold Sp Sm
  linear_combination (-(4 * π ^ 2)) * this

/-- Visszafejtés, képlettel. -/
theorem visszafejt {M J : ℝ} (hM : 0 < M) (h : J ^ 2 ≤ M ^ 4) :
    M = √((Sp M J + Sm M J) / (4 * π)) ∧ |J| = √(Sp M J * Sm M J) / (2 * π) := by
  have hp := Real.pi_pos
  constructor
  · rw [osszeg, mul_div_cancel_left₀ _ (by positivity), Real.sqrt_sq hM.le]
  · rw [szorzat h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
      mul_div_cancel_left₀ _ (by positivity)]

/-- A szorzatból és az arányból is: M² = √P (√R + 1/√R) / (4π). -/
theorem szorzat_es_arany {M J : ℝ} (hM : 0 < M) (hJ : 0 < |J|) (h : J ^ 2 ≤ M ^ 4) :
    M ^ 2 = √(Sp M J * Sm M J) * (√(Sp M J / Sm M J) + 1 / √(Sp M J / Sm M J)) / (4 * π) := by
  have hp := Real.pi_pos
  have hJ2 : 0 < J ^ 2 := by rw [← sq_abs]; positivity
  have hSp : 0 < Sp M J := by unfold Sp; positivity
  have hprod : 0 < Sp M J * Sm M J := by
    rw [szorzat h, mul_pow]; positivity
  have hSm : 0 < Sm M J := (mul_pos_iff_of_pos_left hSp).1 hprod
  have e := osszeg M J
  have a := Real.sq_sqrt hSp.le
  have b := Real.sq_sqrt hSm.le
  have ha := Real.sqrt_pos.2 hSp
  have hb := Real.sqrt_pos.2 hSm
  rw [Real.sqrt_mul hSp.le, Real.sqrt_div hSp.le]
  field_simp
  nlinarith [a, b, e]

/-- Bármely két szám, S₊ ≥ S₋ > 0, pontosan egy lyuké (a forgás irányától eltekintve). -/
theorem egyetlen_lyuk {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ^ 2 ≤ p.1 ^ 4 ∧ Sp p.1 p.2 = x ∧ Sm p.1 p.2 = y := by
  have hp := Real.pi_pos
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have h1 : √((x + y) / (4 * π)) ^ 2 = (x + y) / (4 * π) := Real.sq_sqrt (by positivity)
  have h2 : (√(x * y) / (2 * π)) ^ 2 = x * y / (4 * π ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have h4 : √((x + y) / (4 * π)) ^ 4 - (√(x * y) / (2 * π)) ^ 2 = ((x - y) / (4 * π)) ^ 2 := by
    rw [show √((x + y) / (4 * π)) ^ 4 = (√((x + y) / (4 * π)) ^ 2) ^ 2 by ring, h1, h2]
    field_simp; ring
  have hs : √(√((x + y) / (4 * π)) ^ 4 - (√(x * y) / (2 * π)) ^ 2) = (x - y) / (4 * π) := by
    rw [h4, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))]
  refine ⟨(√((x + y) / (4 * π)), √(x * y) / (2 * π)), ⟨by positivity, by positivity, ?_, ?_, ?_⟩, ?_⟩
  · have := sq_nonneg ((x - y) / (4 * π)); simp only; linarith
  · simp only [Sp]; rw [hs, h1]; field_simp; ring
  · simp only [Sm]; rw [hs, h1]; field_simp; ring
  · rintro ⟨M, J⟩ ⟨hM, hJ, hk, e1, e2⟩
    have hv := visszafejt hM hk
    simp only at hM hJ hk e1 e2
    rw [e1, e2, abs_of_pos hJ] at hv
    exact Prod.ext hv.1 hv.2

/-- A sorban ugyanez: a két irányból a számpár is visszafejthető (l² = a l + 1). -/
theorem sor_visszafejt {a l p q : ℝ} (hl : 0 < l) (_h : l ^ 2 = a * l + 1) :
    q = ((p + q / l) - (p - l * q)) / (l + 1 / l) ∧
    p = (l * (p + q / l) + (1 / l) * (p - l * q)) / (l + 1 / l) := by
  have : 0 < l ^ 2 + 1 := by positivity
  constructor <;> field_simp <;> ring

/-- Töltéssel két szám már nem elég: ugyanaz a két entrópia, két különböző lyuk. Az összeg
2π(2M² − Q²), a szorzat π²(4J² + Q⁴); a töltés mindkettőben benne van. -/
theorem toltessel_nem :
    ∃ M₁ J₁ Q₁ M₂ J₂ Q₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ M₁ ≠ M₂ ∧
      2 * M₁ ^ 2 - Q₁ ^ 2 = 2 * M₂ ^ 2 - Q₂ ^ 2 ∧
      4 * J₁ ^ 2 + Q₁ ^ 4 = 4 * J₂ ^ 2 + Q₂ ^ 4 := by
  refine ⟨2, 1, 0, √(9/2), √(3/4), 1, by norm_num, by positivity, ?_, ?_, ?_⟩
  · intro h
    have := Real.sq_sqrt (show (0:ℝ) ≤ 9/2 by norm_num)
    rw [← h] at this; norm_num at this
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

#print axioms visszafejt
#print axioms szorzat_es_arany
#print axioms egyetlen_lyuk
#print axioms sor_visszafejt
#print axioms toltessel_nem
end Visszafejtes
