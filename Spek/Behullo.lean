/-
A kívülről behulló megfigyelő órája a horizontnál (2026-12-27).
Kérdés: Molnár Gábor. Levezetés és formalizálás: Opus (Claude, Anthropic).

`T x` a behulló saját ideje a horizont átlépéséhez képest, az `x` Kruskal-koordináta függvényében
(`x = 0` a horizont). Bemenet: `T 0 = 0`, és `T` a 0-nál differenciálható, nem nulla deriválttal
(a pálya simán, nem érintőlegesen lépi át a horizontot). Egy külső `s` rapiditású lépés `x`-et
`l = exp (-s)`-szeresére viszi.
-/
import Mathlib

open Filter Topology Real

namespace Behullo

/-- A külső lépés hatása a Kruskal-koordinátára, pontosan. -/
theorem kruskal_lepes (κ s u : ℝ) (hκ : κ ≠ 0) :
    -exp (-κ * (u + s / κ)) = exp (-s) * -exp (-κ * u) := by
  have : -κ * (u + s / κ) = -s + -κ * u := by field_simp; ring
  rw [this, exp_add]; ring

/-- A `l + l² = 1` egyenlet egyetlen pozitív megoldása `1/φ`. -/
theorem arany_iff (l : ℝ) (hl : 0 < l) : l + l ^ 2 = 1 ↔ l = goldenRatio⁻¹ := by
  have hφ : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hp : 0 < goldenRatio := goldenRatio_pos
  have hi : goldenRatio⁻¹ + goldenRatio⁻¹ ^ 2 = 1 := by
    have h1 : goldenRatio⁻¹ * goldenRatio = 1 := inv_mul_cancel₀ hp.ne'
    linear_combination (-(goldenRatio⁻¹) ^ 2) * hφ +
      (goldenRatio⁻¹ * goldenRatio + 1 - goldenRatio⁻¹) * h1
  constructor
  · intro h
    have hpos : 0 < goldenRatio⁻¹ := inv_pos.mpr hp
    have : (l - goldenRatio⁻¹) * (1 + l + goldenRatio⁻¹) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exfalso; linarith
  · rintro rfl; exact hi

/-- Rapiditással: a lépés pontosan akkor teljesíti ezt, ha `s = ln φ`. -/
theorem arany_rapiditas (s : ℝ) : exp (-s) + exp (-s) ^ 2 = 1 ↔ s = log goldenRatio := by
  rw [arany_iff _ (exp_pos _)]
  constructor
  · intro h
    have : exp s = goldenRatio := by
      have := congrArg (·⁻¹) h
      simpa [exp_neg] using this
    rw [← this, log_exp]
  · rintro rfl
    rw [exp_neg, exp_log goldenRatio_pos]

variable {T : ℝ → ℝ} {c l x : ℝ}

/-- A lépések a horizonthoz tartanak. -/
theorem lep_tart (hl0 : 0 < l) (hl1 : l < 1) (x : ℝ) :
    Tendsto (fun n : ℕ => l ^ n * x) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0.le hl1).mul_const x

/-- `T (lⁿx) / (lⁿx) → c`. -/
theorem hanyad (h0 : T 0 = 0) (hd : HasDerivAt T c 0) (hl0 : 0 < l) (hl1 : l < 1) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => T (l ^ n * x) / (l ^ n * x)) atTop (𝓝 c) := by
  have h1 := hd.tendsto_slope
  have h2 : Tendsto (fun n : ℕ => l ^ n * x) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨lep_tart hl0 hl1 x, Eventually.of_forall fun n => ?_⟩
    exact mul_ne_zero (pow_ne_zero _ hl0.ne') hx
  have h3 := h1.comp h2
  refine h3.congr fun n => ?_
  simp [slope_def_field, h0]

/-- **B1.** A hátralévő saját idő lépésenként `l`-szeresére csökken, bármilyen sima átlépésnél. -/
theorem hatralevo (h0 : T 0 = 0) (hd : HasDerivAt T c 0) (hc : c ≠ 0)
    (hl0 : 0 < l) (hl1 : l < 1) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => T (l ^ (n + 1) * x) / T (l ^ n * x)) atTop (𝓝 l) := by
  have h := hanyad h0 hd hl0 hl1 hx
  have h' := (tendsto_add_atTop_iff_nat 1).mpr h
  have := (h'.div h hc).const_mul l
  rw [div_self hc, mul_one] at this
  refine this.congr fun n => ?_
  have e1 : l ^ n * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hl0.ne') hx
  have e2 : l ^ (n + 1) * x = l * (l ^ n * x) := by ring
  simp only [Pi.div_apply]
  rw [e2]
  by_cases hT : T (l ^ n * x) = 0
  · simp [hT]
  · field_simp

/-- Egy lépés hossza a behulló saját óráján. -/
def d (T : ℝ → ℝ) (l x : ℝ) (n : ℕ) : ℝ := T (l ^ n * x) - T (l ^ (n + 1) * x)

/-- A lépéshossz a koordinátához viszonyítva. -/
theorem d_hanyad (h0 : T 0 = 0) (hd : HasDerivAt T c 0) (hl0 : 0 < l) (hl1 : l < 1) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => d T l x n / (l ^ n * x)) atTop (𝓝 (c * (1 - l))) := by
  have h := hanyad h0 hd hl0 hl1 hx
  have h' := ((tendsto_add_atTop_iff_nat 1).mpr h).mul_const l
  have := h.sub h'
  rw [show c - c * l = c * (1 - l) by ring] at this
  refine this.congr fun n => ?_
  have e1 : l ^ n ≠ 0 := pow_ne_zero _ hl0.ne'
  have e3 : l ≠ 0 := hl0.ne'
  unfold d
  rw [pow_succ]
  field_simp

/-- **B3.** A két következő lépés összege osztva ezzel a lépéssel `l + l²`-hez tart. -/
theorem ket_lepes (h0 : T 0 = 0) (hd : HasDerivAt T c 0) (hc : c ≠ 0)
    (hl0 : 0 < l) (hl1 : l < 1) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => (d T l x (n + 1) + d T l x (n + 2)) / d T l x n) atTop
      (𝓝 (l + l ^ 2)) := by
  have h := d_hanyad h0 hd hl0 hl1 hx
  have hne : c * (1 - l) ≠ 0 := mul_ne_zero hc (by linarith)
  have h1 := ((tendsto_add_atTop_iff_nat 1).mpr h).mul_const l
  have h2 := ((tendsto_add_atTop_iff_nat 2).mpr h).mul_const (l ^ 2)
  have := (h1.add h2).div h hne
  rw [show (c * (1 - l) * l + c * (1 - l) * l ^ 2) / (c * (1 - l)) = l + l ^ 2 by
    field_simp] at this
  refine this.congr fun n => ?_
  have e1 : l ^ n * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hl0.ne') hx
  have e3 : l ≠ 0 := hl0.ne'
  simp only [Pi.div_apply]
  have a1 : d T l x (n + 1) / (l ^ (n + 1) * x) * l = d T l x (n + 1) / (l ^ n * x) := by
    rw [pow_succ]; field_simp
  have a2 : d T l x (n + 2) / (l ^ (n + 2) * x) * l ^ 2 = d T l x (n + 2) / (l ^ n * x) := by
    rw [pow_add]; field_simp
  rw [a1, a2, ← add_div, div_div_div_cancel_right₀ e1]

/-- **Főtétel.** A behulló óráján a lépések pontosan akkor követik a horizontnál visszafelé a
Fibonacci-szabályt (egy lépés = a két következő összege), ha a külső lépés az aranylépés. -/
theorem fotetel (h0 : T 0 = 0) (hd : HasDerivAt T c 0) (hc : c ≠ 0) (s : ℝ) (hs : 0 < s)
    (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => (d T (exp (-s)) x (n + 1) + d T (exp (-s)) x (n + 2)) /
      d T (exp (-s)) x n) atTop (𝓝 1) ↔ s = log goldenRatio := by
  have h := ket_lepes (l := exp (-s)) h0 hd hc (exp_pos _) (by rw [exp_lt_one_iff]; linarith) hx
  rw [← arany_rapiditas]
  constructor
  · intro h1; exact tendsto_nhds_unique h h1
  · intro h1; rwa [h1] at h

/-- **B4.** A végtelen sok külső lépés összege a behulló óráján véges: a kezdeti hátralévő idő. -/
theorem osszeg (h0 : T 0 = 0) (hd : HasDerivAt T c 0) (hl0 : 0 < l) (hl1 : l < 1) (x : ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, d T l x n) atTop (𝓝 (T x)) := by
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, d T l x n = T x - T (l ^ N * x) := by
    intro N
    have := Finset.sum_range_sub' (fun n => T (l ^ n * x)) N
    simpa [d] using this
  simp_rw [e]
  have h := (hd.continuousAt.tendsto.comp (lep_tart hl0 hl1 x)).const_sub (T x)
  simpa [h0, Function.comp_def] using h

end Behullo

#print axioms Behullo.fotetel
#print axioms Behullo.hatralevo
#print axioms Behullo.osszeg
#print axioms Behullo.kruskal_lepes
