/-
  TermikusFordulat.lean
  A horizont állapotainak számlálása a termikus fordulatban, aranylépésenként; és a szögfelbontás megfordítása.

  Bemenet, nem tétel: K = A/8π (Bianchi 2012), a 2π szögű termikus fordulat (Unruh/KMS), és az a feltevés,
  hogy egységnyi K-ra minden lépés egy pontot ad. A zárulási tétel a Gelfond–Schneider-tételt
  kimondott feltevésként használja (`Peldany.GelfondSchneider`).
  Irány: Molnár Gábor. A szögfelbontás megfordítása és a faktorszabály: Dotti (ChatGPT, OpenAI) kézi bizonyítása.
  A termikus számlálás és a formalizálás: Opus (Claude, Anthropic).
-/
import Spek.HorizontSzamlalas
import Spek.Peldanyszam

namespace Termikus

open Real Filter Topology

/-! ### 1. A termikus fordulat -/

/-- Hány `ln b` nagyságú lépés fér a 2π szögű termikus fordulatba. -/
noncomputable def lepes (b : ℝ) : ℝ := 2 * π / log b

/-- A pontok (valós) száma A felületen, K = A/8π mellett. -/
noncomputable def pont (b A : ℝ) : ℝ := A / (8 * π) * lepes b

/-- **A negyed kijön, de minden alapra.** A φ kiesik: az 1/4-et a 2π és a K = A/8π adja. -/
theorem quarter_any_base {b : ℝ} (hb : 1 < b) (A : ℝ) : pont b A * log b = A / 4 := by
  have := (log_pos hb).ne'
  have := pi_pos.ne'
  unfold pont lepes
  field_simp
  ring

/-- Egy pont területe 4·ln b. -/
theorem point_area {b : ℝ} (hb : 1 < b) : pont b (4 * log b) = 1 := by
  have := (log_pos hb).ne'
  have := pi_pos.ne'
  unfold pont lepes
  field_simp
  ring

/-- A pont területe meghatározza az alapot: a mért területkvantum kiválasztaná a szabályt. -/
theorem area_selects_base {b c : ℝ} (hb : 1 < b) (hc : 1 < c) : 4 * log b = 4 * log c ↔ b = c := by
  constructor
  · intro h
    exact log_injOn_pos (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  · rintro rfl; rfl

/-- A hozzá tartozó frekvencia κ·ΔA/8π = T·ln b, ahol T = κ/2π. -/
theorem line_frequency (b κ : ℝ) : κ * (4 * log b) / (8 * π) = κ / (2 * π) * log b := by
  have := pi_pos.ne'
  field_simp
  ring

/-- **Soha nem zárul be.** Algebrai b > 1 mellett egész számú lépés nem ad ki egész számú teljes fordulatot. -/
theorem never_closes (GS : Peldany.GelfondSchneider) {b : ℝ} (hb : 1 < b) (ba : IsAlgebraic ℚ b)
    (N : ℕ) {k : ℕ} (hk : 1 ≤ k) : N * log b ≠ 2 * π * k := by
  intro h
  have hb0 : 0 < b := by linarith
  refine Peldany.log_ne_pi GS (pow_pos hb0 N) (ba.pow N) (a := 2 * k) ?_ ?_ ?_
  · exact (isAlgebraic_algebraMap (2 : ℚ)).mul (isAlgebraic_algebraMap (k : ℚ))
  · positivity
  · rw [log_pow, h]; ring

/-- Az arany eset. -/
theorem golden_never_closes (GS : Peldany.GelfondSchneider) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    N * log goldenRatio ≠ 2 * π * k :=
  never_closes GS one_lt_goldenRatio Peldany.gold_alg N hk

/-- **A valódi fúziós számlálás** (k = 3, ⌊pont⌋ + 1 pont) entrópiája A-val osztva 1/4-hez tart. -/
theorem fusion_quarter :
    Tendsto (fun A : ℝ => log (Horizont.fuz 3 2 (⌊pont goldenRatio A⌋₊ + 1) 0) / A) atTop (𝓝 (1 / 4)) := by
  have lg : 0 < log goldenRatio := log_pos one_lt_goldenRatio
  have c0 : 0 < lepes goldenRatio / (8 * π) := by unfold lepes; have := pi_pos; positivity
  have pe : ∀ A, pont goldenRatio A = lepes goldenRatio / (8 * π) * A := fun A => by unfold pont; ring
  have pt : Tendsto (pont goldenRatio) atTop atTop := by
    simp_rw [funext pe]; exact tendsto_id.const_mul_atTop c0
  have ft : Tendsto (fun A => ⌊pont goldenRatio A⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp pt
  have h1 := (Horizont.entropy_constant.comp ft).div_atTop tendsto_id
  have h2 : Tendsto (fun A => (⌊pont goldenRatio A⌋₊ : ℝ) / pont goldenRatio A) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp pt
  have h3 : Tendsto (fun A : ℝ => log goldenRatio / A) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (h1.add h3).add (h2.mul_const (1 / 4))
  rw [zero_add, zero_add, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  have hp : pont goldenRatio A ≠ 0 := by rw [pe]; positivity
  have q : (1 : ℝ) / 4 = pont goldenRatio A * log goldenRatio / A := by
    rw [quarter_any_base one_lt_goldenRatio]; field_simp
  simp only [Function.comp, id]
  rw [q]
  field_simp
  ring

/-! ### 2. A szögfelbontás megfordítása (Dotti) -/

/-- Két pozitív meredekség szögének összege akkor és csak akkor az 1/x szöge, ha x(y+z) = yz − 1. -/
lemma angle_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    arctan (1 / x) = arctan (1 / y) + arctan (1 / z) ↔ x * (y + z) = y * z - 1 := by
  constructor
  · intro h
    have hlt : arctan (1 / y) + arctan (1 / z) < π / 2 := h ▸ arctan_lt_pi_div_two _
    have e : arctan (1 / z) < arctan y := by
      have := arctan_inv_of_pos hy
      rw [one_div] at hlt
      linarith
    have yz : 1 < y * z := by
      have := arctan_strictMono.lt_iff_lt.mp e
      rwa [div_lt_iff₀ hz] at this
    rw [arctan_add (by rw [div_mul_div_comm, one_mul, div_lt_one (by positivity)]; exact yz)] at h
    have := arctan_injective h
    have d : 1 - 1 / y * (1 / z) ≠ 0 := by
      rw [div_mul_div_comm, one_mul]
      have : 1 / (y * z) < 1 := by rw [div_lt_one (by positivity)]; exact yz
      linarith
    rw [div_eq_div_iff hx.ne' d] at this
    field_simp at this
    linarith
  · intro h
    have yz : 1 < y * z := by have : 0 < x * (y + z) := by positivity
                              linarith
    rw [arctan_add (by rw [div_mul_div_comm, one_mul, div_lt_one (by positivity)]; exact yz)]
    congr 1
    have d : 1 - 1 / y * (1 / z) ≠ 0 := by
      rw [div_mul_div_comm, one_mul]
      have : 1 / (y * z) < 1 := by rw [div_lt_one (by positivity)]; exact yz
      linarith
    rw [div_eq_div_iff hx.ne' d]
    field_simp
    linarith

/-- **Megfordítás:** a szög pontosan akkor válik szét a rekurzió szerint, ha a fémes invariáns 1. -/
theorem split_iff_invariant {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    arctan (1 / x) = arctan (a / y) + arctan (1 / (x + a * y)) ↔ y ^ 2 - a * x * y - x ^ 2 = 1 := by
  have h := angle_iff hx (div_pos hy ha) (show 0 < x + a * y by positivity)
  rw [one_div_div] at h
  rw [h]
  have := ha.ne'
  constructor
  · intro e
    field_simp at e
    have : a * (y ^ 2 - a * x * y - x ^ 2) = a * 1 := by nlinarith [e]
    exact mul_left_cancel₀ ha.ne' this
  · intro e
    field_simp
    nlinarith [e]

/-- **A szögmegmaradás egymagában nem választ:** egész számokra a felbontás az (y−x)(z−x) = x²+1 faktorozás. -/
theorem split_iff_factor {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    arctan (1 / (x : ℝ)) = arctan (1 / (y : ℝ)) + arctan (1 / (z : ℝ)) ↔ (y - x) * (z - x) = x ^ 2 + 1 := by
  rw [angle_iff (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)]
  constructor
  · intro h
    have : x * (y + z) = y * z - 1 := by exact_mod_cast h
    linarith
  · intro h
    have : x * (y + z) = y * z - 1 := by linarith
    exact_mod_cast this

/-- Ellenpélda: 3-nál két felbontás van, {5, 8} és {4, 13}. -/
theorem two_splits :
    arctan (1 / ((3 : ℤ) : ℝ)) = arctan (1 / ((5 : ℤ) : ℝ)) + arctan (1 / ((8 : ℤ) : ℝ)) ∧
    arctan (1 / ((3 : ℤ) : ℝ)) = arctan (1 / ((4 : ℤ) : ℝ)) + arctan (1 / ((13 : ℤ) : ℝ)) :=
  ⟨(split_iff_factor (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num),
   (split_iff_factor (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)⟩

end Termikus

#print axioms Termikus.quarter_any_base
#print axioms Termikus.point_area
#print axioms Termikus.area_selects_base
#print axioms Termikus.line_frequency
#print axioms Termikus.golden_never_closes
#print axioms Termikus.fusion_quarter
#print axioms Termikus.split_iff_invariant
#print axioms Termikus.split_iff_factor
#print axioms Termikus.two_splits
