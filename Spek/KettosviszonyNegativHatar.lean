/-
  KettosviszonyNegativHatar.lean
  Az „Egyetlen szám” tétel negatív oldalának éles határa.

  K = (1 - t^(x+y)) (1 - t^(y+z)) / ((1 - t^(x+y+z)) (1 - t^y)).
  Az ablak-tétel (KettosviszonyAblak) negatív t-re -1/φ² ≤ t < 0-ig szólt. Itt:
  • ha -r* < t < 0, akkor K egyetlen értéke megadja y-t és az {x, z} párt (neg_sharp_injective);
  • t = -r*-nál K(1, 2, 2) = K(3, 2, 3) (neg_sharp), tehát a határ éles.
  r* = 0,41978908…, a hétszög-polinom P(t) = t⁶ + 4t⁵ + 6t⁴ + 7t³ + 6t² + 4t + 1 gyöke:
  t + 1/t = u-val u³ + 4u² + 3u − 1 = 0, és r* + 1/r* = 1 + 2cos(π/7); a közös érték
  K = 2cos(2π/7) (ezeket számolással ellenőriztük, a Lean-fájl a P(t₀) = 0 alakot használja).

  A bizonyítás az ablak-tétel két lépésének élesítése az előjel (paritás) felhasználásával:
  1. y: K − 1 = t^y·J, és J alsó és felső korlátja közti rés t²-szerese pontosan
     (1 − t)⁴·P(t) > 0;
  2. a kisebb szélső köz: 1 − C = t^m·H, H > 0, és H(m) > t²·H(m′) minden m < m′ esetén;
     az éles eset m = 1, d = 1 vs. m′ = 3, d′ = 0, ahol a rés (1 − t)³·P(t) + (t² − t^y)·(…) > 0.
  A polinom-egyenlőtlenségeket a (-21/50, 0) sávon Bernstein-alakú tanúk igazolják
  (minden együttható nemnegatív racionális szám).

  Fordítás: lakefile.toml-ban [[lean_lib]] name = "Ablak" (a KettosviszonyAblak.lean Ablak.lean
  néven), `lake build Ablak`, utána `lake env lean KettosviszonyNegativHatar.lean`.
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.

  Felvetés: ChatGPT (GPT-6) 3. feladata (Opus_R9); a határ, a bizonyítás és a formalizálás:
  Opus (Claude Opus 5.5), Opus_R10, 2026-12-15. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Spek.KettosviszonyAblak

namespace KettosviszonyAblak

/-- A hétszög-polinom. -/
def Phept (t : ℝ) : ℝ := t ^ 6 + 4 * t ^ 5 + 6 * t ^ 4 + 7 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1

/-! ## Bernstein-tanúk: polinom-egyenlőtlenségek a (-21/50, 0) sávon -/

lemma pos_LB0 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (2 - (1 + t ^ 2) * t ^ 2) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (2 - (1 + t ^ 2) * t ^ 2) =
      (12500000/194481 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 4) +
      (50000000/194481 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 3) +
      (24632500/64827 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 2) +
      (47795000/194481 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 1) +
      (11203019/194481 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 4), mul_pos (pow_pos h1 1) (pow_pos h2 3), mul_pos (pow_pos h1 2) (pow_pos h2 2), mul_pos (pow_pos h1 3) (pow_pos h2 1), mul_pos (pow_pos h1 4) (pow_pos h2 0)]

lemma pos_LD {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t - (1 + t ^ 2) * t ^ 2) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t - (1 + t ^ 2) * t ^ 2) =
      (6250000/194481 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 4) +
      (22375000/194481 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 3) +
      (9507500/64827 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 2) +
      (14920000/194481 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 1) +
      (2328019/194481 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 4), mul_pos (pow_pos h1 1) (pow_pos h2 3), mul_pos (pow_pos h1 2) (pow_pos h2 2), mul_pos (pow_pos h1 3) (pow_pos h2 1), mul_pos (pow_pos h1 4) (pow_pos h2 0)]

lemma pos_L2 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t - (1 + t ^ 2) * t ^ 4) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t - (1 + t ^ 2) * t ^ 4) =
      (15625000000/85766121 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 6) +
      (9687500000/9529569 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 5) +
      (67187500000/28588707 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 4) +
      (246875000000/85766121 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 3) +
      (6231992500/3176523 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 2) +
      (19988365000/28588707 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 1) +
      (8490531379/85766121 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 6), mul_pos (pow_pos h1 1) (pow_pos h2 5), mul_pos (pow_pos h1 2) (pow_pos h2 4), mul_pos (pow_pos h1 3) (pow_pos h2 3), mul_pos (pow_pos h1 4) (pow_pos h2 2), mul_pos (pow_pos h1 5) (pow_pos h2 1), mul_pos (pow_pos h1 6) (pow_pos h2 0)]

lemma pos_LC {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) =
      (15625000000/85766121 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 6) +
      (31250000000/28588707 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 5) +
      (78125000000/28588707 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 4) +
      (311342375000/85766121 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 3) +
      (76805307500/28588707 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 2) +
      (29768240000/28588707 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 1) +
      (13895406379/85766121 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 6), mul_pos (pow_pos h1 1) (pow_pos h2 5), mul_pos (pow_pos h1 2) (pow_pos h2 4), mul_pos (pow_pos h1 3) (pow_pos h2 3), mul_pos (pow_pos h1 4) (pow_pos h2 2), mul_pos (pow_pos h1 5) (pow_pos h2 1), mul_pos (pow_pos h1 6) (pow_pos h2 0)]

lemma cA0 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (2 - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 10) - t ^ 2 * (2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 3) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (2 - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 10) - t ^ 2 * (2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 3) =
      (1220703125000000000000000/3243919932521508681 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 14) +
      (2441406250000000000000000/463417133217358383 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 13) +
      (15822998046875000000000000/463417133217358383 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 12) +
      (62922851562500000000000000/463417133217358383 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 11) +
      (171512423535156250000000000/463417133217358383 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 10) +
      (338940315652343750000000000/463417133217358383 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 9) +
      (166899326972617187500000000/154472377739119461 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 8) +
      (1310252823013437500000000000/1081306644173836227 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 7) +
      (160090400755335296875000000/154472377739119461 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 6) +
      (311577942329917192812500000/463417133217358383 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 5) +
      (150828062935323982900000000/463417133217358383 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 4) +
      (52779200627286449149625000/463417133217358383 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 3) +
      (12604373748267772865532500/463417133217358383 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 2) +
      (1835406460390259569690000/463417133217358383 : ℝ) * ((-t) ^ 13 * (t + 21 / 50) ^ 1) +
      (858339189932781010486181/3243919932521508681 : ℝ) * ((-t) ^ 14 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 14), mul_pos (pow_pos h1 1) (pow_pos h2 13), mul_pos (pow_pos h1 2) (pow_pos h2 12), mul_pos (pow_pos h1 3) (pow_pos h2 11), mul_pos (pow_pos h1 4) (pow_pos h2 10), mul_pos (pow_pos h1 5) (pow_pos h2 9), mul_pos (pow_pos h1 6) (pow_pos h2 8), mul_pos (pow_pos h1 7) (pow_pos h2 7), mul_pos (pow_pos h1 8) (pow_pos h2 6), mul_pos (pow_pos h1 9) (pow_pos h2 5), mul_pos (pow_pos h1 10) (pow_pos h2 4), mul_pos (pow_pos h1 11) (pow_pos h2 3), mul_pos (pow_pos h1 12) (pow_pos h2 2), mul_pos (pow_pos h1 13) (pow_pos h2 1), mul_pos (pow_pos h1 14) (pow_pos h2 0)]

lemma cA1 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t - (1 + t ^ 2) * t ^ 4) * (1 - t ^ 10) - t ^ 2 * (2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 5) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t - (1 + t ^ 2) * t ^ 4) * (1 - t ^ 10) - t ^ 2 * (2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 5) =
      (1525878906250000000000000000/1430568690241985328321 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 16) +
      (23773193359375000000000000000/1430568690241985328321 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 15) +
      (57651367187500000000000000000/476856230080661776107 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 14) +
      (111380615234375000000000000000/204366955748855046903 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 13) +
      (348066947509765625000000000000/204366955748855046903 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 12) +
      (266368131835937500000000000000/68122318582951682301 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 11) +
      (1393241337929101562500000000000/204366955748855046903 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 10) +
      (13160147517972496093750000000000/1430568690241985328321 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 9) +
      (1541460202805897304687500000000/158952076693553925369 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 8) +
      (11444632973663184062500000000000/1430568690241985328321 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 7) +
      (1049580066641691410265625000000/204366955748855046903 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 6) +
      (172379781733788758031250000000/68122318582951682301 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 5) +
      (190775759398115294609375000000/204366955748855046903 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 4) +
      (50544246903861326042509625000/204366955748855046903 : ℝ) * ((-t) ^ 13 * (t + 21 / 50) ^ 3) +
      (20880011677805627341532942500/476856230080661776107 : ℝ) * ((-t) ^ 14 * (t + 21 / 50) ^ 2) +
      (6450379178155835343995530000/1430568690241985328321 : ℝ) * ((-t) ^ 15 * (t + 21 / 50) ^ 1) +
      (273664429725511952699405821/1430568690241985328321 : ℝ) * ((-t) ^ 16 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 16), mul_pos (pow_pos h1 1) (pow_pos h2 15), mul_pos (pow_pos h1 2) (pow_pos h2 14), mul_pos (pow_pos h1 3) (pow_pos h2 13), mul_pos (pow_pos h1 4) (pow_pos h2 12), mul_pos (pow_pos h1 5) (pow_pos h2 11), mul_pos (pow_pos h1 6) (pow_pos h2 10), mul_pos (pow_pos h1 7) (pow_pos h2 9), mul_pos (pow_pos h1 8) (pow_pos h2 8), mul_pos (pow_pos h1 9) (pow_pos h2 7), mul_pos (pow_pos h1 10) (pow_pos h2 6), mul_pos (pow_pos h1 11) (pow_pos h2 5), mul_pos (pow_pos h1 12) (pow_pos h2 4), mul_pos (pow_pos h1 13) (pow_pos h2 3), mul_pos (pow_pos h1 14) (pow_pos h2 2), mul_pos (pow_pos h1 15) (pow_pos h2 1), mul_pos (pow_pos h1 16) (pow_pos h2 0)]

lemma cA2 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) * (1 - t ^ 10) - t ^ 2 * (2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 5) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) * (1 - t ^ 10) - t ^ 2 * (2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 5) =
      (1525878906250000000000000000/1430568690241985328321 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 16) +
      (24414062500000000000000000000/1430568690241985328321 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 15) +
      (60855712890625000000000000000/476856230080661776107 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 14) +
      (120977502441406250000000000000/204366955748855046903 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 13) +
      (389513492919921875000000000000/204366955748855046903 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 12) +
      (307604728515625000000000000000/68122318582951682301 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 11) +
      (1663555327186914062500000000000/204366955748855046903 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 10) +
      (16286867305570152343750000000000/1430568690241985328321 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 9) +
      (1983515586106678554687500000000/158952076693553925369 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 8) +
      (15374633266631934062500000000000/1430568690241985328321 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 7) +
      (1480088269766691410265625000000/204366955748855046903 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 6) +
      (257095755525232202343437500000/68122318582951682301 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 5) +
      (304197983457266959292187500000/204366955748855046903 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 4) +
      (87581715358724972178125000000/204366955748855046903 : ℝ) * ((-t) ^ 13 * (t + 21 / 50) ^ 3) +
      (40370803809768946584590567500/476856230080661776107 : ℝ) * ((-t) ^ 14 * (t + 21 / 50) ^ 2) +
      (14593285792796640293480905000/1430568690241985328321 : ℝ) * ((-t) ^ 15 * (t + 21 / 50) ^ 1) +
      (801394101272559898569530821/1430568690241985328321 : ℝ) * ((-t) ^ 16 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 16), mul_pos (pow_pos h1 1) (pow_pos h2 15), mul_pos (pow_pos h1 2) (pow_pos h2 14), mul_pos (pow_pos h1 3) (pow_pos h2 13), mul_pos (pow_pos h1 4) (pow_pos h2 12), mul_pos (pow_pos h1 5) (pow_pos h2 11), mul_pos (pow_pos h1 6) (pow_pos h2 10), mul_pos (pow_pos h1 7) (pow_pos h2 9), mul_pos (pow_pos h1 8) (pow_pos h2 8), mul_pos (pow_pos h1 9) (pow_pos h2 7), mul_pos (pow_pos h1 10) (pow_pos h2 6), mul_pos (pow_pos h1 11) (pow_pos h2 5), mul_pos (pow_pos h1 12) (pow_pos h2 4), mul_pos (pow_pos h1 13) (pow_pos h2 3), mul_pos (pow_pos h1 14) (pow_pos h2 2), mul_pos (pow_pos h1 15) (pow_pos h2 1), mul_pos (pow_pos h1 16) (pow_pos h2 0)]

lemma cB {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (2 - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 8) - t ^ 2 * (2 - (1 + t ^ 2) * t ^ 3) * (1 - t ^ 3) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (2 - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 8) - t ^ 2 * (2 - (1 + t ^ 2) * t ^ 3) * (1 - t ^ 3) =
      (488281250000000000000/7355827511386641 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 12) +
      (1953125000000000000000/2451942503795547 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 11) +
      (10699121093750000000000/2451942503795547 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 10) +
      (106129882812500000000000/7355827511386641 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 9) +
      (26208628554687500000000/817314167931849 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 8) +
      (41238277369531250000000/817314167931849 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 7) +
      (20179062889843750000000/350277500542221 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 6) +
      (39281504722359687500000/817314167931849 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 5) +
      (23744116837612268750000/817314167931849 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 4) +
      (91149052536201050000000/7355827511386641 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 3) +
      (8662995414345837500000/2451942503795547 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 2) +
      (1477983934223787500000/2451942503795547 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 1) +
      (340648342514180136641/7355827511386641 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 12), mul_pos (pow_pos h1 1) (pow_pos h2 11), mul_pos (pow_pos h1 2) (pow_pos h2 10), mul_pos (pow_pos h1 3) (pow_pos h2 9), mul_pos (pow_pos h1 4) (pow_pos h2 8), mul_pos (pow_pos h1 5) (pow_pos h2 7), mul_pos (pow_pos h1 6) (pow_pos h2 6), mul_pos (pow_pos h1 7) (pow_pos h2 5), mul_pos (pow_pos h1 8) (pow_pos h2 4), mul_pos (pow_pos h1 9) (pow_pos h2 3), mul_pos (pow_pos h1 10) (pow_pos h2 2), mul_pos (pow_pos h1 11) (pow_pos h2 1), mul_pos (pow_pos h1 12) (pow_pos h2 0)]

lemma cC {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) * (1 - t ^ 8) - t ^ 2 * (2 - (1 + t ^ 2) * t ^ 3) * (1 - t ^ 5) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) * (1 - t ^ 8) - t ^ 2 * (2 - (1 + t ^ 2) * t ^ 3) * (1 - t ^ 5) =
      (610351562500000000000000/3243919932521508681 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 14) +
      (1220703125000000000000000/463417133217358383 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 13) +
      (7903808593750000000000000/463417133217358383 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 12) +
      (31362680664062500000000000/463417133217358383 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 11) +
      (85176227246093750000000000/463417133217358383 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 10) +
      (167409399525390625000000000/463417133217358383 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 9) +
      (81805016091757812500000000/154472377739119461 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 8) +
      (635554607733327343750000000/1081306644173836227 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 7) +
      (76583097959600140625000000/154472377739119461 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 6) +
      (146345487357700187500000000/463417133217358383 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 5) +
      (69152195135919517231250000/463417133217358383 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 4) +
      (23433856166167342000375000/463417133217358383 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 3) +
      (5358480583551563238625000/463417133217358383 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 2) +
      (734517751520606901125000/463417133217358383 : ℝ) * ((-t) ^ 13 * (t + 21 / 50) ^ 1) +
      (314611016569964667883681/3243919932521508681 : ℝ) * ((-t) ^ 14 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 14), mul_pos (pow_pos h1 1) (pow_pos h2 13), mul_pos (pow_pos h1 2) (pow_pos h2 12), mul_pos (pow_pos h1 3) (pow_pos h2 11), mul_pos (pow_pos h1 4) (pow_pos h2 10), mul_pos (pow_pos h1 5) (pow_pos h2 9), mul_pos (pow_pos h1 6) (pow_pos h2 8), mul_pos (pow_pos h1 7) (pow_pos h2 7), mul_pos (pow_pos h1 8) (pow_pos h2 6), mul_pos (pow_pos h1 9) (pow_pos h2 5), mul_pos (pow_pos h1 10) (pow_pos h2 4), mul_pos (pow_pos h1 11) (pow_pos h2 3), mul_pos (pow_pos h1 12) (pow_pos h2 2), mul_pos (pow_pos h1 13) (pow_pos h2 1), mul_pos (pow_pos h1 14) (pow_pos h2 0)]

lemma cD1 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 8) - t ^ 4 * (2 - (1 + t ^ 2) * t ^ 3) * (1 - t ^ 5) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 8) - t ^ 4 * (2 - (1 + t ^ 2) * t ^ 3) * (1 - t ^ 5) =
      (610351562500000000000000/3243919932521508681 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 14) +
      (1184082031250000000000000/463417133217358383 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 13) +
      (7443115234375000000000000/463417133217358383 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 12) +
      (4099609375000000000000000/66202447602479769 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 11) +
      (75783364355468750000000000/463417133217358383 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 10) +
      (144911280273437500000000000/463417133217358383 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 9) +
      (68909889160156250000000000/154472377739119461 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 8) +
      (520907956747775781250000000/1081306644173836227 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 7) +
      (61025437394829828125000000/154472377739119461 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 6) +
      (113191593021593573125000000/463417133217358383 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 5) +
      (7394959823216170306250000/66202447602479769 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 4) +
      (16894739651020006075000000/463417133217358383 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 3) +
      (3690600982337612237500000/463417133217358383 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 2) +
      (476454411059671700000000/463417133217358383 : ℝ) * ((-t) ^ 13 * (t + 21 / 50) ^ 1) +
      (186967532863146234741319/3243919932521508681 : ℝ) * ((-t) ^ 14 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 14), mul_pos (pow_pos h1 1) (pow_pos h2 13), mul_pos (pow_pos h1 2) (pow_pos h2 12), mul_pos (pow_pos h1 3) (pow_pos h2 11), mul_pos (pow_pos h1 4) (pow_pos h2 10), mul_pos (pow_pos h1 5) (pow_pos h2 9), mul_pos (pow_pos h1 6) (pow_pos h2 8), mul_pos (pow_pos h1 7) (pow_pos h2 7), mul_pos (pow_pos h1 8) (pow_pos h2 6), mul_pos (pow_pos h1 9) (pow_pos h2 5), mul_pos (pow_pos h1 10) (pow_pos h2 4), mul_pos (pow_pos h1 11) (pow_pos h2 3), mul_pos (pow_pos h1 12) (pow_pos h2 2), mul_pos (pow_pos h1 13) (pow_pos h2 1), mul_pos (pow_pos h1 14) (pow_pos h2 0)]

lemma cD2 {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (1 + t - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 8) - t ^ 2 * (1 + t ^ 2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 5) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (1 + t - (1 + t ^ 2) * t ^ 2) * (1 - t ^ 8) - t ^ 2 * (1 + t ^ 2 + (1 + t ^ 2) * t ^ 4) * (1 - t ^ 5) =
      (12207031250000000000000/154472377739119461 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 13) +
      (153564453125000000000000/154472377739119461 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 12) +
      (295439453125000000000000/51490792579706487 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 11) +
      (3105458984375000000000000/154472377739119461 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 10) +
      (7362472730468750000000000/154472377739119461 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 9) +
      (1383908277343750000000000/17163597526568829 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 8) +
      (5146037149447656250000000/51490792579706487 : ℝ) * ((-t) ^ 6 * (t + 21 / 50) ^ 7) +
      (4718660571714109375000000/51490792579706487 : ℝ) * ((-t) ^ 7 * (t + 21 / 50) ^ 6) +
      (1062545962894669375000000/17163597526568829 : ℝ) * ((-t) ^ 8 * (t + 21 / 50) ^ 5) +
      (4670387529504106250000000/154472377739119461 : ℝ) * ((-t) ^ 9 * (t + 21 / 50) ^ 4) +
      (1585729153323959775125000/154472377739119461 : ℝ) * ((-t) ^ 10 * (t + 21 / 50) ^ 3) +
      (115831720697052031607500/51490792579706487 : ℝ) * ((-t) ^ 11 * (t + 21 / 50) ^ 2) +
      (42206488617549058602050/154472377739119461 : ℝ) * ((-t) ^ 12 * (t + 21 / 50) ^ 1) +
      (1896382626533749785089/154472377739119461 : ℝ) * ((-t) ^ 13 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 13), mul_pos (pow_pos h1 1) (pow_pos h2 12), mul_pos (pow_pos h1 2) (pow_pos h2 11), mul_pos (pow_pos h1 3) (pow_pos h2 10), mul_pos (pow_pos h1 4) (pow_pos h2 9), mul_pos (pow_pos h1 5) (pow_pos h2 8), mul_pos (pow_pos h1 6) (pow_pos h2 7), mul_pos (pow_pos h1 7) (pow_pos h2 6), mul_pos (pow_pos h1 8) (pow_pos h2 5), mul_pos (pow_pos h1 9) (pow_pos h2 4), mul_pos (pow_pos h1 10) (pow_pos h2 3), mul_pos (pow_pos h1 11) (pow_pos h2 2), mul_pos (pow_pos h1 12) (pow_pos h2 1), mul_pos (pow_pos h1 13) (pow_pos h2 0)]

lemma pos_G {t : ℝ} (ha : -21 / 50 < t) (hb : t < 0) :
    0 < (t ^ 5 + t ^ 4 - 3 * t ^ 3 + 1) := by
  have h1 : (0 : ℝ) < -t := by linarith
  have h2 : (0 : ℝ) < t + 21 / 50 := by linarith
  have key : (t ^ 5 + t ^ 4 - 3 * t ^ 3 + 1) =
      (312500000/4084101 : ℝ) * ((-t) ^ 0 * (t + 21 / 50) ^ 5) +
      (1562500000/4084101 : ℝ) * ((-t) ^ 1 * (t + 21 / 50) ^ 4) +
      (3125000000/4084101 : ℝ) * ((-t) ^ 2 * (t + 21 / 50) ^ 3) +
      (3194457500/4084101 : ℝ) * ((-t) ^ 3 * (t + 21 / 50) ^ 2) +
      (1711139050/4084101 : ℝ) * ((-t) ^ 4 * (t + 21 / 50) ^ 1) +
      (387597449/4084101 : ℝ) * ((-t) ^ 5 * (t + 21 / 50) ^ 0) := by ring
  rw [key]
  linarith [mul_pos (pow_pos h1 0) (pow_pos h2 5), mul_pos (pow_pos h1 1) (pow_pos h2 4), mul_pos (pow_pos h1 2) (pow_pos h2 3), mul_pos (pow_pos h1 3) (pow_pos h2 2), mul_pos (pow_pos h1 4) (pow_pos h2 1), mul_pos (pow_pos h1 5) (pow_pos h2 0)]

lemma pos_R {s u : ℝ} (hs : -21 / 50 < s) (hsu : s < u) (hu : u ≤ 0) :
    0 < s ^ 5 + s ^ 4*u + 4*s ^ 4 + s ^ 3*u ^ 2 + 4*s ^ 3*u + 6*s ^ 3 + s ^ 2*u ^ 3 + 4*s ^ 2*u ^ 2 + 6*s ^ 2*u + 7*s ^ 2 + s*u ^ 4 + 4*s*u ^ 3 + 6*s*u ^ 2 + 7*s*u + 6*s + u ^ 5 + 4*u ^ 4 + 6*u ^ 3 + 7*u ^ 2 + 6*u + 4 := by
  have h1 : (0 : ℝ) < -s := by linarith
  have h2 : (0 : ℝ) < s + 21 / 50 := by linarith
  have h3 : (0 : ℝ) ≤ -u := by linarith
  have h4 : (0 : ℝ) < u + 21 / 50 := by linarith
  have key : s ^ 5 + s ^ 4*u + 4*s ^ 4 + s ^ 3*u ^ 2 + 4*s ^ 3*u + 6*s ^ 3 + s ^ 2*u ^ 3 + 4*s ^ 2*u ^ 2 + 6*s ^ 2*u + 7*s ^ 2 + s*u ^ 4 + 4*s*u ^ 3 + 6*s*u ^ 2 + 7*s*u + 6*s + u ^ 5 + 4*u ^ 4 + 6*u ^ 3 + 7*u ^ 2 + 6*u + 4 =
      (390625000000000000/16679880978201 : ℝ) * (((-s) ^ 0 * (s + 21 / 50) ^ 5) * ((-u) ^ 0 * (u + 21 / 50) ^ 5)) +
      (1707031250000000000/16679880978201 : ℝ) * (((-s) ^ 0 * (s + 21 / 50) ^ 5) * ((-u) ^ 1 * (u + 21 / 50) ^ 4)) +
      (3042460937500000000/16679880978201 : ℝ) * (((-s) ^ 0 * (s + 21 / 50) ^ 5) * ((-u) ^ 2 * (u + 21 / 50) ^ 3)) +
      (2748034375000000000/16679880978201 : ℝ) * (((-s) ^ 0 * (s + 21 / 50) ^ 5) * ((-u) ^ 3 * (u + 21 / 50) ^ 2)) +
      (1255841000000000000/16679880978201 : ℝ) * (((-s) ^ 0 * (s + 21 / 50) ^ 5) * ((-u) ^ 4 * (u + 21 / 50) ^ 1)) +
      (232585030937500000/16679880978201 : ℝ) * (((-s) ^ 0 * (s + 21 / 50) ^ 5) * ((-u) ^ 5 * (u + 21 / 50) ^ 0)) +
      (1707031250000000000/16679880978201 : ℝ) * (((-s) ^ 1 * (s + 21 / 50) ^ 4) * ((-u) ^ 0 * (u + 21 / 50) ^ 5)) +
      (7425273437500000000/16679880978201 : ℝ) * (((-s) ^ 1 * (s + 21 / 50) ^ 4) * ((-u) ^ 1 * (u + 21 / 50) ^ 4)) +
      (13190300000000000000/16679880978201 : ℝ) * (((-s) ^ 1 * (s + 21 / 50) ^ 4) * ((-u) ^ 2 * (u + 21 / 50) ^ 3)) +
      (11884672250000000000/16679880978201 : ℝ) * (((-s) ^ 1 * (s + 21 / 50) ^ 4) * ((-u) ^ 3 * (u + 21 / 50) ^ 2)) +
      (5423881030937500000/16679880978201 : ℝ) * (((-s) ^ 1 * (s + 21 / 50) ^ 4) * ((-u) ^ 4 * (u + 21 / 50) ^ 1)) +
      (1004885185625000000/16679880978201 : ℝ) * (((-s) ^ 1 * (s + 21 / 50) ^ 4) * ((-u) ^ 5 * (u + 21 / 50) ^ 0)) +
      (3042460937500000000/16679880978201 : ℝ) * (((-s) ^ 2 * (s + 21 / 50) ^ 3) * ((-u) ^ 0 * (u + 21 / 50) ^ 5)) +
      (13190300000000000000/16679880978201 : ℝ) * (((-s) ^ 2 * (s + 21 / 50) ^ 3) * ((-u) ^ 1 * (u + 21 / 50) ^ 4)) +
      (23380961312500000000/16679880978201 : ℝ) * (((-s) ^ 2 * (s + 21 / 50) ^ 3) * ((-u) ^ 2 * (u + 21 / 50) ^ 3)) +
      (21038927905937500000/16679880978201 : ℝ) * (((-s) ^ 2 * (s + 21 / 50) ^ 3) * ((-u) ^ 3 * (u + 21 / 50) ^ 2)) +
      (9600312685625000000/16679880978201 : ℝ) * (((-s) ^ 2 * (s + 21 / 50) ^ 3) * ((-u) ^ 4 * (u + 21 / 50) ^ 1)) +
      (1781744214062500000/16679880978201 : ℝ) * (((-s) ^ 2 * (s + 21 / 50) ^ 3) * ((-u) ^ 5 * (u + 21 / 50) ^ 0)) +
      (2748034375000000000/16679880978201 : ℝ) * (((-s) ^ 3 * (s + 21 / 50) ^ 2) * ((-u) ^ 0 * (u + 21 / 50) ^ 5)) +
      (11884672250000000000/16679880978201 : ℝ) * (((-s) ^ 3 * (s + 21 / 50) ^ 2) * ((-u) ^ 1 * (u + 21 / 50) ^ 4)) +
      (21038927905937500000/16679880978201 : ℝ) * (((-s) ^ 3 * (s + 21 / 50) ^ 2) * ((-u) ^ 2 * (u + 21 / 50) ^ 3)) +
      (18924086123125000000/16679880978201 : ℝ) * (((-s) ^ 3 * (s + 21 / 50) ^ 2) * ((-u) ^ 3 * (u + 21 / 50) ^ 2)) +
      (8643798589062500000/16679880978201 : ℝ) * (((-s) ^ 3 * (s + 21 / 50) ^ 2) * ((-u) ^ 4 * (u + 21 / 50) ^ 1)) +
      (1609239681250000000/16679880978201 : ℝ) * (((-s) ^ 3 * (s + 21 / 50) ^ 2) * ((-u) ^ 5 * (u + 21 / 50) ^ 0)) +
      (1255841000000000000/16679880978201 : ℝ) * (((-s) ^ 4 * (s + 21 / 50) ^ 1) * ((-u) ^ 0 * (u + 21 / 50) ^ 5)) +
      (5423881030937500000/16679880978201 : ℝ) * (((-s) ^ 4 * (s + 21 / 50) ^ 1) * ((-u) ^ 1 * (u + 21 / 50) ^ 4)) +
      (9600312685625000000/16679880978201 : ℝ) * (((-s) ^ 4 * (s + 21 / 50) ^ 1) * ((-u) ^ 2 * (u + 21 / 50) ^ 3)) +
      (8643798589062500000/16679880978201 : ℝ) * (((-s) ^ 4 * (s + 21 / 50) ^ 1) * ((-u) ^ 3 * (u + 21 / 50) ^ 2)) +
      (3958648431250000000/16679880978201 : ℝ) * (((-s) ^ 4 * (s + 21 / 50) ^ 1) * ((-u) ^ 4 * (u + 21 / 50) ^ 1)) +
      (740741089062500000/16679880978201 : ℝ) * (((-s) ^ 4 * (s + 21 / 50) ^ 1) * ((-u) ^ 5 * (u + 21 / 50) ^ 0)) +
      (232585030937500000/16679880978201 : ℝ) * (((-s) ^ 5 * (s + 21 / 50) ^ 0) * ((-u) ^ 0 * (u + 21 / 50) ^ 5)) +
      (1004885185625000000/16679880978201 : ℝ) * (((-s) ^ 5 * (s + 21 / 50) ^ 0) * ((-u) ^ 1 * (u + 21 / 50) ^ 4)) +
      (1781744214062500000/16679880978201 : ℝ) * (((-s) ^ 5 * (s + 21 / 50) ^ 0) * ((-u) ^ 2 * (u + 21 / 50) ^ 3)) +
      (1609239681250000000/16679880978201 : ℝ) * (((-s) ^ 5 * (s + 21 / 50) ^ 0) * ((-u) ^ 3 * (u + 21 / 50) ^ 2)) +
      (740741089062500000/16679880978201 : ℝ) * (((-s) ^ 5 * (s + 21 / 50) ^ 0) * ((-u) ^ 4 * (u + 21 / 50) ^ 1)) +
      (139669185625000000/16679880978201 : ℝ) * (((-s) ^ 5 * (s + 21 / 50) ^ 0) * ((-u) ^ 5 * (u + 21 / 50) ^ 0)) := by ring
  rw [key]
  linarith [mul_pos (mul_pos (pow_pos h1 0) (pow_pos h2 5)) (mul_pos (by norm_num : (0:ℝ) < (-u) ^ 0) (pow_pos h4 5)), mul_nonneg (mul_pos (pow_pos h1 0) (pow_pos h2 5)).le (mul_nonneg (pow_nonneg h3 1) (pow_pos h4 4).le), mul_nonneg (mul_pos (pow_pos h1 0) (pow_pos h2 5)).le (mul_nonneg (pow_nonneg h3 2) (pow_pos h4 3).le), mul_nonneg (mul_pos (pow_pos h1 0) (pow_pos h2 5)).le (mul_nonneg (pow_nonneg h3 3) (pow_pos h4 2).le), mul_nonneg (mul_pos (pow_pos h1 0) (pow_pos h2 5)).le (mul_nonneg (pow_nonneg h3 4) (pow_pos h4 1).le), mul_nonneg (mul_pos (pow_pos h1 0) (pow_pos h2 5)).le (mul_nonneg (pow_nonneg h3 5) (pow_pos h4 0).le), mul_pos (mul_pos (pow_pos h1 1) (pow_pos h2 4)) (mul_pos (by norm_num : (0:ℝ) < (-u) ^ 0) (pow_pos h4 5)), mul_nonneg (mul_pos (pow_pos h1 1) (pow_pos h2 4)).le (mul_nonneg (pow_nonneg h3 1) (pow_pos h4 4).le), mul_nonneg (mul_pos (pow_pos h1 1) (pow_pos h2 4)).le (mul_nonneg (pow_nonneg h3 2) (pow_pos h4 3).le), mul_nonneg (mul_pos (pow_pos h1 1) (pow_pos h2 4)).le (mul_nonneg (pow_nonneg h3 3) (pow_pos h4 2).le), mul_nonneg (mul_pos (pow_pos h1 1) (pow_pos h2 4)).le (mul_nonneg (pow_nonneg h3 4) (pow_pos h4 1).le), mul_nonneg (mul_pos (pow_pos h1 1) (pow_pos h2 4)).le (mul_nonneg (pow_nonneg h3 5) (pow_pos h4 0).le), mul_pos (mul_pos (pow_pos h1 2) (pow_pos h2 3)) (mul_pos (by norm_num : (0:ℝ) < (-u) ^ 0) (pow_pos h4 5)), mul_nonneg (mul_pos (pow_pos h1 2) (pow_pos h2 3)).le (mul_nonneg (pow_nonneg h3 1) (pow_pos h4 4).le), mul_nonneg (mul_pos (pow_pos h1 2) (pow_pos h2 3)).le (mul_nonneg (pow_nonneg h3 2) (pow_pos h4 3).le), mul_nonneg (mul_pos (pow_pos h1 2) (pow_pos h2 3)).le (mul_nonneg (pow_nonneg h3 3) (pow_pos h4 2).le), mul_nonneg (mul_pos (pow_pos h1 2) (pow_pos h2 3)).le (mul_nonneg (pow_nonneg h3 4) (pow_pos h4 1).le), mul_nonneg (mul_pos (pow_pos h1 2) (pow_pos h2 3)).le (mul_nonneg (pow_nonneg h3 5) (pow_pos h4 0).le), mul_pos (mul_pos (pow_pos h1 3) (pow_pos h2 2)) (mul_pos (by norm_num : (0:ℝ) < (-u) ^ 0) (pow_pos h4 5)), mul_nonneg (mul_pos (pow_pos h1 3) (pow_pos h2 2)).le (mul_nonneg (pow_nonneg h3 1) (pow_pos h4 4).le), mul_nonneg (mul_pos (pow_pos h1 3) (pow_pos h2 2)).le (mul_nonneg (pow_nonneg h3 2) (pow_pos h4 3).le), mul_nonneg (mul_pos (pow_pos h1 3) (pow_pos h2 2)).le (mul_nonneg (pow_nonneg h3 3) (pow_pos h4 2).le), mul_nonneg (mul_pos (pow_pos h1 3) (pow_pos h2 2)).le (mul_nonneg (pow_nonneg h3 4) (pow_pos h4 1).le), mul_nonneg (mul_pos (pow_pos h1 3) (pow_pos h2 2)).le (mul_nonneg (pow_nonneg h3 5) (pow_pos h4 0).le), mul_pos (mul_pos (pow_pos h1 4) (pow_pos h2 1)) (mul_pos (by norm_num : (0:ℝ) < (-u) ^ 0) (pow_pos h4 5)), mul_nonneg (mul_pos (pow_pos h1 4) (pow_pos h2 1)).le (mul_nonneg (pow_nonneg h3 1) (pow_pos h4 4).le), mul_nonneg (mul_pos (pow_pos h1 4) (pow_pos h2 1)).le (mul_nonneg (pow_nonneg h3 2) (pow_pos h4 3).le), mul_nonneg (mul_pos (pow_pos h1 4) (pow_pos h2 1)).le (mul_nonneg (pow_nonneg h3 3) (pow_pos h4 2).le), mul_nonneg (mul_pos (pow_pos h1 4) (pow_pos h2 1)).le (mul_nonneg (pow_nonneg h3 4) (pow_pos h4 1).le), mul_nonneg (mul_pos (pow_pos h1 4) (pow_pos h2 1)).le (mul_nonneg (pow_nonneg h3 5) (pow_pos h4 0).le), mul_pos (mul_pos (pow_pos h1 5) (pow_pos h2 0)) (mul_pos (by norm_num : (0:ℝ) < (-u) ^ 0) (pow_pos h4 5)), mul_nonneg (mul_pos (pow_pos h1 5) (pow_pos h2 0)).le (mul_nonneg (pow_nonneg h3 1) (pow_pos h4 4).le), mul_nonneg (mul_pos (pow_pos h1 5) (pow_pos h2 0)).le (mul_nonneg (pow_nonneg h3 2) (pow_pos h4 3).le), mul_nonneg (mul_pos (pow_pos h1 5) (pow_pos h2 0)).le (mul_nonneg (pow_nonneg h3 3) (pow_pos h4 2).le), mul_nonneg (mul_pos (pow_pos h1 5) (pow_pos h2 0)).le (mul_nonneg (pow_nonneg h3 4) (pow_pos h4 1).le), mul_nonneg (mul_pos (pow_pos h1 5) (pow_pos h2 0)).le (mul_nonneg (pow_nonneg h3 5) (pow_pos h4 0).le)]

/-! ## Hatványbecslések negatív t-re (|t| < 1) -/

lemma le_even_pow {t : ℝ} (h0 : t < 0) (ht : |t| < 1) {k n : ℕ} (hk : Even k) (hn : k ≤ n + 1) :
    t ^ n ≤ t ^ k := by
  rcases Nat.even_or_odd n with he | ho
  · have hkn : k ≤ n := by
      obtain ⟨a, ha⟩ := hk; obtain ⟨b, hb⟩ := he; omega
    have := (pow_bounds ht hkn).2
    rwa [hk.pow_abs] at this
  · have h1 := ho.pow_neg h0
    have h2 := hk.pow_nonneg t
    linarith

lemma ge_odd_pow {t : ℝ} (h0 : t < 0) (ht : |t| < 1) {k n : ℕ} (hk : Odd k) (hn : k ≤ n + 1) :
    t ^ k ≤ t ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · have h1 := hk.pow_neg h0
    have h2 := he.pow_nonneg t
    linarith
  · have hkn : k ≤ n := by
      obtain ⟨a, ha⟩ := hk; obtain ⟨b, hb⟩ := ho; omega
    have := (pow_bounds ht hkn).1
    rwa [abs_of_neg h0, hk.neg_pow, neg_neg] at this

lemma neg_even_le_pow {t : ℝ} (ht : |t| < 1) {k n : ℕ} (hk : Even k) (hn : k ≤ n) :
    -(t ^ k) ≤ t ^ n := by
  have := (pow_bounds ht hn).1
  rwa [hk.pow_abs] at this

lemma frac_le' {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hc : 0 ≤ c) (hac : a ≤ c) (hdb : d ≤ b) :
    a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd]
  calc a * d ≤ c * d := mul_le_mul_of_nonneg_right hac hd.le
    _ ≤ c * b := mul_le_mul_of_nonneg_left hdb hc

lemma cmp_lt {H H' Ln Ld Un Ud c : ℝ} (hLd : 0 < Ld) (hUd : 0 < Ud) (hc : 0 ≤ c)
    (hH : Ln / Ld ≤ H) (hH' : H' ≤ Un / Ud) (cert : 0 < Ln * Ud - c * Un * Ld) : c * H' < H := by
  have h1 : c * H' ≤ c * (Un / Ud) := mul_le_mul_of_nonneg_left hH' hc
  have h2 : c * (Un / Ud) < Ln / Ld := by
    rw [mul_div_assoc', div_lt_div_iff₀ hUd hLd]; linarith
  linarith

/-! ## 1. lépés: y egyértelmű (J-korlátok) -/

lemma J_lower {t : ℝ} (h0 : t < 0) (ht : |t| < 1) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) : (1 - t ^ 2) ^ 2 / ((1 - t ^ 3) * (1 - t)) ≤ C t x y z / (1 - t ^ y) := by
  have ax : t ^ x ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have az : t ^ z ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have aS : t ^ 3 ≤ t ^ (x + y + z) := ge_odd_pow h0 ht (by decide) (by omega)
  have ay : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at ay
  have h2 := pos_one_sub_pow ht (n := 2) (by norm_num)
  have h3 := pos_one_sub_pow ht (n := 3) (by norm_num)
  have h1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hS := pos_one_sub_pow ht (n := x + y + z) (by omega)
  have hY := pos_one_sub_pow ht hy
  rw [C, div_div, div_le_div_iff₀ (mul_pos h3 h1) (mul_pos hS hY)]
  have n1 : (1 - t ^ 2) ^ 2 ≤ (1 - t ^ x) * (1 - t ^ z) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h2.le (by linarith)
  have d1 : (1 - t ^ (x + y + z)) * (1 - t ^ y) ≤ (1 - t ^ 3) * (1 - t) :=
    mul_le_mul (by linarith) (by linarith) hY.le h3.le
  calc (1 - t ^ 2) ^ 2 * ((1 - t ^ (x + y + z)) * (1 - t ^ y))
      ≤ (1 - t ^ 2) ^ 2 * ((1 - t ^ 3) * (1 - t)) := mul_le_mul_of_nonneg_left d1 (sq_nonneg _)
    _ ≤ (1 - t ^ x) * (1 - t ^ z) * ((1 - t ^ 3) * (1 - t)) :=
        mul_le_mul_of_nonneg_right n1 (mul_pos h3 h1).le

lemma J_upper {t : ℝ} (h0 : t < 0) (ht : |t| < 1) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) : C t x y z / (1 - t ^ y) ≤ (1 - t) ^ 2 / ((1 - t ^ 4) * (1 - t ^ 2)) := by
  have ax : t ^ 1 ≤ t ^ x := ge_odd_pow h0 ht (by decide) (by omega)
  have az : t ^ 1 ≤ t ^ z := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at ax az
  have aS : t ^ (x + y + z) ≤ t ^ 4 := le_even_pow h0 ht (by decide) (by omega)
  have ay : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have h2 := pos_one_sub_pow ht (n := 2) (by norm_num)
  have h4 := pos_one_sub_pow ht (n := 4) (by norm_num)
  have hS := pos_one_sub_pow ht (n := x + y + z) (by omega)
  have hY := pos_one_sub_pow ht hy
  have hz1 := pos_one_sub_pow ht hz
  rw [C, div_div, div_le_div_iff₀ (mul_pos hS hY) (mul_pos h4 h2)]
  have n1 : (1 - t ^ x) * (1 - t ^ z) ≤ (1 - t) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hz1.le (by linarith)
  have d1 : (1 - t ^ 4) * (1 - t ^ 2) ≤ (1 - t ^ (x + y + z)) * (1 - t ^ y) :=
    mul_le_mul (by linarith) (by linarith) h2.le hS.le
  calc (1 - t ^ x) * (1 - t ^ z) * ((1 - t ^ 4) * (1 - t ^ 2))
      ≤ (1 - t) ^ 2 * ((1 - t ^ 4) * (1 - t ^ 2)) :=
        mul_le_mul_of_nonneg_right n1 (mul_pos h4 h2).le
    _ ≤ (1 - t) ^ 2 * ((1 - t ^ (x + y + z)) * (1 - t ^ y)) :=
        mul_le_mul_of_nonneg_left d1 (sq_nonneg _)

/-- Az 1. lépés éles egyenlőtlensége: a különbség pontosan (1 - t)⁴ · P(t). -/
lemma stage1_gap {t : ℝ} (ht : |t| < 1) (hP : 0 < Phept t) :
    t ^ 2 * ((1 - t) ^ 2 / ((1 - t ^ 4) * (1 - t ^ 2))) < (1 - t ^ 2) ^ 2 / ((1 - t ^ 3) * (1 - t)) := by
  have h4 := pos_one_sub_pow ht (n := 4) (by norm_num)
  have h2 := pos_one_sub_pow ht (n := 2) (by norm_num)
  have h3 := pos_one_sub_pow ht (n := 3) (by norm_num)
  have h1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos h4 h2) (mul_pos h3 h1)]
  have e : (1 - t ^ 2) ^ 2 * ((1 - t ^ 4) * (1 - t ^ 2)) - t ^ 2 * (1 - t) ^ 2 * ((1 - t ^ 3) * (1 - t))
      = (1 - t) ^ 4 * Phept t := by unfold Phept; ring
  have : 0 < (1 - t) ^ 4 * Phept t := mul_pos (pow_pos h1 4) hP
  linarith

lemma stage1 {t : ℝ} (h0 : t < 0) (ht : |t| < 1) (hP : 0 < Phept t)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z') (hlt : y < y')
    (h : K t x y z = K t x' y' z') : False := by
  have e1 := K_sub_one ht hx hy hz
  have e2 := K_sub_one ht hx' hy' hz'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h3 : t ^ y * (C t x y z / (1 - t ^ y)) =
      t ^ y * (t ^ (n + 1) * (C t x' (y + n + 1) z' / (1 - t ^ (y + n + 1)))) := by
    rw [← mul_assoc, ← pow_add, show y + (n + 1) = y + n + 1 by omega, ← e1, ← e2, h]
  have hJ := mul_left_cancel₀ (pow_ne_zero y h0.ne) h3
  have lo := J_lower h0 ht hx hy hz
  have lo' := J_lower h0 ht hx' hy' hz'
  have up := J_upper h0 ht hx' hy' hz'
  have gap := stage1_gap ht hP
  have h2 := pos_one_sub_pow ht (n := 2) (by norm_num)
  have h3' := pos_one_sub_pow ht (n := 3) (by norm_num)
  have h1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hinf : 0 < (1 - t ^ 2) ^ 2 / ((1 - t ^ 3) * (1 - t)) := div_pos (pow_pos h2 2) (mul_pos h3' h1)
  have hJ' : 0 < C t x' (y + n + 1) z' / (1 - t ^ (y + n + 1)) := lt_of_lt_of_le hinf lo'
  have hn : t ^ (n + 1) ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have i1 : t ^ (n + 1) * (C t x' (y + n + 1) z' / (1 - t ^ (y + n + 1))) ≤
      t ^ 2 * (C t x' (y + n + 1) z' / (1 - t ^ (y + n + 1))) := mul_le_mul_of_nonneg_right hn hJ'.le
  have i2 : t ^ 2 * (C t x' (y + n + 1) z' / (1 - t ^ (y + n + 1))) ≤
      t ^ 2 * ((1 - t) ^ 2 / ((1 - t ^ 4) * (1 - t ^ 2))) := mul_le_mul_of_nonneg_left up (sq_nonneg t)
  linarith

/-! ## 2. lépés: a kisebb szélső köz (H-korlátok) -/

lemma H_lo_d0 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) :
    (2 - (1 + t ^ 2) * t ^ 2) / (1 - t ^ 3) ≤ H t m y 0 := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have hw : t ^ m ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hS : t ^ 3 ≤ t ^ (m + y + m) := ge_odd_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + m) (by omega)
  have h3 := pos_one_sub_pow ht (n := 3) (by norm_num)
  have hn := pos_LB0 ha h0
  unfold H
  simp only [pow_zero, add_zero]
  have k1 : (1 + t ^ y) * t ^ m ≤ (1 + t ^ y) * t ^ 2 := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ y) * t ^ 2 ≤ (1 + t ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  exact frac_le' h3 hden (by linarith) (by linarith) (by linarith)

lemma H_lo_d1 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) :
    (1 + t - (1 + t ^ 2) * t ^ 2) / (1 - t ^ 5) ≤ H t m y 1 := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have hw : t ^ (m + 1) ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hS : t ^ 5 ≤ t ^ (m + y + (m + 1)) := ge_odd_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + (m + 1)) (by omega)
  have h5 := pos_one_sub_pow ht (n := 5) (by norm_num)
  have hn := pos_LD ha h0
  unfold H
  rw [pow_one]
  have k1 : (1 + t ^ y) * t ^ (m + 1) ≤ (1 + t ^ y) * t ^ 2 := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ y) * t ^ 2 ≤ (1 + t ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  exact frac_le' h5 hden (by linarith) (by linarith) (by linarith)

lemma H_lo_d1m2 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y : ℕ} (hm : 2 ≤ m) (hy : 1 ≤ y) :
    (1 + t - (1 + t ^ 2) * t ^ 4) / (1 - t ^ 5) ≤ H t m y 1 := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have hw : t ^ (m + 1) ≤ t ^ 4 := le_even_pow h0 ht (by decide) (by omega)
  have hS : t ^ 5 ≤ t ^ (m + y + (m + 1)) := ge_odd_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + (m + 1)) (by omega)
  have h5 := pos_one_sub_pow ht (n := 5) (by norm_num)
  have hn := pos_L2 ha h0
  unfold H
  rw [pow_one]
  have k1 : (1 + t ^ y) * t ^ (m + 1) ≤ (1 + t ^ y) * t ^ 4 := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ y) * t ^ 4 ≤ (1 + t ^ 2) * t ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact frac_le' h5 hden (by linarith) (by linarith) (by linarith)

lemma H_lo_d2 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y d : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y)
    (hd : 2 ≤ d) : (1 + t ^ 3 - (1 + t ^ 2) * t ^ 4) / (1 - t ^ 5) ≤ H t m y d := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have hp : t ^ 3 ≤ t ^ d := ge_odd_pow h0 ht (by decide) (by omega)
  have hw : t ^ (m + d) ≤ t ^ 4 := le_even_pow h0 ht (by decide) (by omega)
  have hS : t ^ 5 ≤ t ^ (m + y + (m + d)) := ge_odd_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  have h5 := pos_one_sub_pow ht (n := 5) (by norm_num)
  have hn := pos_LC ha h0
  unfold H
  have k1 : (1 + t ^ y) * t ^ (m + d) ≤ (1 + t ^ y) * t ^ 4 := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ y) * t ^ 4 ≤ (1 + t ^ 2) * t ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact frac_le' h5 hden (by linarith) (by linarith) (by linarith)

lemma H_pos {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y d : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) :
    0 < H t m y d := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have h3 := pos_one_sub_pow ht (n := 3) (by norm_num)
  have h5 := pos_one_sub_pow ht (n := 5) (by norm_num)
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · exact lt_of_lt_of_le (div_pos (pos_LB0 ha h0) h3) (H_lo_d0 ha h0 hm hy)
    · exact lt_of_lt_of_le (div_pos (pos_LD ha h0) h5) (H_lo_d1 ha h0 hm hy)
  · exact lt_of_lt_of_le (div_pos (pos_LC ha h0) h5) (H_lo_d2 ha h0 hm hy hd)

lemma H_up3 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y d : ℕ} (hm : 3 ≤ m) (hy : 1 ≤ y) :
    H t m y d ≤ (2 - (1 + t ^ 2) * t ^ 3) / (1 - t ^ 8) := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have h2 := pos_one_sub_pow ht (n := 2) (by norm_num)
  have hp : t ^ d ≤ 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have := le_even_pow h0 ht even_two (n := d) (by omega); linarith
  have hw : t ^ 3 ≤ t ^ (m + d) := ge_odd_pow h0 ht (by decide) (by omega)
  have hS : t ^ (m + y + (m + d)) ≤ t ^ 8 := le_even_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  have h8 := pos_one_sub_pow ht (n := 8) (by norm_num)
  have ht3 : t ^ 3 < 0 := (by decide : Odd 3).pow_neg h0
  unfold H
  have k1 : (1 + t ^ y) * t ^ 3 ≤ (1 + t ^ y) * t ^ (m + d) := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ 2) * t ^ 3 ≤ (1 + t ^ y) * t ^ 3 := mul_le_mul_of_nonpos_right (by linarith) ht3.le
  have hU : 0 ≤ 2 - (1 + t ^ 2) * t ^ 3 := by nlinarith [sq_nonneg t]
  exact frac_le' hden h8 hU (by linarith) (by linarith)

lemma H_up3d {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y d : ℕ} (hm : 3 ≤ m) (hy : 1 ≤ y)
    (hd : 1 ≤ d) : H t m y d ≤ (1 + t ^ 2 + (1 + t ^ 2) * t ^ 4) / (1 - t ^ 8) := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have hp : t ^ d ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hw : -(t ^ 4) ≤ t ^ (m + d) := neg_even_le_pow ht (by decide) (by omega)
  have hS : t ^ (m + y + (m + d)) ≤ t ^ 8 := le_even_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  have h8 := pos_one_sub_pow ht (n := 8) (by norm_num)
  have ht4 : 0 ≤ t ^ 4 := by positivity
  unfold H
  have k1 : (1 + t ^ y) * -(t ^ 4) ≤ (1 + t ^ y) * t ^ (m + d) := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ 2) * -(t ^ 4) ≤ (1 + t ^ y) * -(t ^ 4) :=
    mul_le_mul_of_nonpos_right (by linarith) (by linarith)
  have hU : 0 ≤ 1 + t ^ 2 + (1 + t ^ 2) * t ^ 4 := by positivity
  exact frac_le' hden h8 hU (by linarith) (by linarith)

lemma H_up4 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) {m y d : ℕ} (hm : 4 ≤ m) (hy : 1 ≤ y) :
    H t m y d ≤ (2 + (1 + t ^ 2) * t ^ 4) / (1 - t ^ 10) := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hq1 : t ^ 1 ≤ t ^ y := ge_odd_pow h0 ht (by decide) (by omega)
  rw [pow_one] at hq1
  have h2 := pos_one_sub_pow ht (n := 2) (by norm_num)
  have hp : t ^ d ≤ 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have := le_even_pow h0 ht even_two (n := d) (by omega); linarith
  have hw : -(t ^ 4) ≤ t ^ (m + d) := neg_even_le_pow ht (by decide) (by omega)
  have hS : t ^ (m + y + (m + d)) ≤ t ^ 10 := le_even_pow h0 ht (by decide) (by omega)
  have hden := pos_one_sub_pow ht (n := m + y + (m + d)) (by omega)
  have h10 := pos_one_sub_pow ht (n := 10) (by norm_num)
  have ht4 : 0 ≤ t ^ 4 := by positivity
  unfold H
  have k1 : (1 + t ^ y) * -(t ^ 4) ≤ (1 + t ^ y) * t ^ (m + d) := mul_le_mul_of_nonneg_left hw (by linarith)
  have k2 : (1 + t ^ 2) * -(t ^ 4) ≤ (1 + t ^ y) * -(t ^ 4) :=
    mul_le_mul_of_nonpos_right (by linarith) (by linarith)
  have hU : 0 ≤ 2 + (1 + t ^ 2) * t ^ 4 := by positivity
  exact frac_le' hden h10 hU (by linarith) (by linarith)

/-- Az éles eset: H(1, y, 1) > t² · H(3, y, 0), minden y-ra. Az (1, 2, 2) ~ (3, 2, 3) ütközés
ennek y = 2-es egyenlőségi esete t = -r*-nál. -/
lemma D3 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) (hP : 0 < Phept t) {y : ℕ} (hy : 1 ≤ y) :
    t ^ 2 * H t 3 y 0 < H t 1 y 1 := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hq2 : t ^ y ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hG := pos_G ha h0
  have hd1 := pos_one_sub_pow ht (n := 1 + y + (1 + 1)) (by omega)
  have hd2 := pos_one_sub_pow ht (n := 3 + y + (3 + 0)) (by omega)
  have e1 : t ^ (1 + y + (1 + 1)) = t ^ y * t ^ 3 := by
    rw [show 1 + y + (1 + 1) = y + 3 by omega, pow_add]
  have e2 : t ^ (3 + y + (3 + 0)) = t ^ y * t ^ 6 := by
    rw [show 3 + y + (3 + 0) = y + 6 by omega, pow_add]
  rw [e1] at hd1
  rw [e2] at hd2
  unfold H
  rw [e1, e2, show (1 : ℕ) + 1 = 2 from rfl, show (3 : ℕ) + 0 = 3 from rfl, pow_zero, pow_one]
  rw [mul_div_assoc', div_lt_div_iff₀ hd2 hd1]
  have h1 : 0 < 1 - t := by linarith
  have e : (1 + t - (1 + t ^ y) * t ^ 2) * (1 - t ^ y * t ^ 6) -
      t ^ 2 * (1 + 1 - (1 + t ^ y) * t ^ 3) * (1 - t ^ y * t ^ 3) =
      (1 - t) ^ 3 * Phept t + (t ^ 2 - t ^ y) * (t ^ 2 * (t ^ 5 + t ^ 4 - 3 * t ^ 3 + 1)) := by
    unfold Phept; ring
  have i1 : 0 < (1 - t) ^ 3 * Phept t := mul_pos (pow_pos h1 3) hP
  have i2 : 0 ≤ (t ^ 2 - t ^ y) * (t ^ 2 * (t ^ 5 + t ^ 4 - 3 * t ^ 3 + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg t) hG.le)
  linarith

lemma stage2 {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) (hP : 0 < Phept t) {m m' y d d' : ℕ}
    (hm : 1 ≤ m) (hy : 1 ≤ y) (hlt : m < m')
    (hB : t ^ m * H t m y d = t ^ m' * H t m' y d') : False := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hH : H t m y d = t ^ (n + 1) * H t (m + n + 1) y d' := by
    have : t ^ m * H t m y d = t ^ m * (t ^ (n + 1) * H t (m + n + 1) y d') := by
      rw [hB, ← mul_assoc, ← pow_add, show m + (n + 1) = m + n + 1 by omega]
    exact mul_left_cancel₀ (pow_ne_zero m h0.ne) this
  have Hp := H_pos ha h0 (d := d) hm hy
  have Hp' := H_pos ha h0 (d := d') (m := m + n + 1) (by omega) hy
  rcases Nat.even_or_odd (n + 1) with he | ho
  swap
  · have := ho.pow_neg h0
    have := mul_neg_of_neg_of_pos this Hp'
    linarith
  have hn1 : 1 ≤ n := by obtain ⟨a, ha⟩ := he; omega
  have hn2 : t ^ (n + 1) ≤ t ^ 2 := le_even_pow h0 ht even_two (by omega)
  have hnn : 0 ≤ t ^ (n + 1) := he.pow_nonneg t
  -- elég: c · H' < H valamely c ≥ t^(n+1)-re
  have fin : ∀ c : ℝ, t ^ (n + 1) ≤ c → c * H t (m + n + 1) y d' < H t m y d → False := by
    intro c hc hlt'
    have : t ^ (n + 1) * H t (m + n + 1) y d' ≤ c * H t (m + n + 1) y d' :=
      mul_le_mul_of_nonneg_right hc Hp'.le
    linarith
  have h3 := pos_one_sub_pow ht (n := 3) (by norm_num)
  have h5 := pos_one_sub_pow ht (n := 5) (by norm_num)
  have h8 := pos_one_sub_pow ht (n := 8) (by norm_num)
  have h10 := pos_one_sub_pow ht (n := 10) (by norm_num)
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- m = 1, m' = n + 2 ≥ 3
    have hm1 : m = 1 := by omega
    subst hm1
    have U := H_up3 ha h0 (d := d') (m := 1 + n + 1) (by omega) hy
    rcases Nat.lt_or_ge d 2 with hd | hd
    · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · exact fin _ hn2 (cmp_lt h3 h8 t2 (H_lo_d0 ha h0 hm hy) U (cB ha h0))
      · -- d = 1
        rcases Nat.lt_or_ge n 3 with hn3 | hn3
        · -- n + 1 páros és < 4: n = 1, m' = 3
          have hn : n = 1 := by obtain ⟨a, ha⟩ := he; omega
          subst hn
          rcases Nat.eq_zero_or_pos d' with rfl | hd'
          · exact fin _ hn2 (D3 ha h0 hP hy)
          · exact fin _ hn2 (cmp_lt h5 h8 t2 (H_lo_d1 ha h0 hm hy)
              (H_up3d ha h0 (m := 1 + 1 + 1) (by omega) hy hd') (cD2 ha h0))
        · have hn4 : t ^ (n + 1) ≤ t ^ 4 := le_even_pow h0 ht (by decide) (by omega)
          exact fin _ hn4 (cmp_lt h5 h8 (by positivity) (H_lo_d1 ha h0 hm hy) U (cD1 ha h0))
    · exact fin _ hn2 (cmp_lt h5 h8 t2 (H_lo_d2 ha h0 hm hy hd) U (cC ha h0))
  · -- m ≥ 2, m' ≥ 4
    have U := H_up4 ha h0 (d := d') (m := m + n + 1) (by omega) hy
    rcases Nat.lt_or_ge d 2 with hd | hd
    · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · exact fin _ hn2 (cmp_lt h3 h10 t2 (H_lo_d0 ha h0 hm hy) U (cA0 ha h0))
      · exact fin _ hn2 (cmp_lt h5 h10 t2 (H_lo_d1m2 ha h0 hm2 hy) U (cA1 ha h0))
    · exact fin _ hn2 (cmp_lt h5 h10 t2 (H_lo_d2 ha h0 hm hy hd) U (cA2 ha h0))

/-! ## A tétel -/

/-- **Éles negatív ablak-tétel.** Ha -21/50 < t < 0 és P(t) > 0 (P a hétszög-polinom), akkor
K egyetlen értéke megadja y-t és az {x, z} párt. A (-21/50, 0) sávban P(t) > 0 pontosan akkor,
ha t > -r* (`neg_sharp`). -/
theorem neg_sharp_injective {t : ℝ} (ha : -21 / 50 < t) (h0 : t < 0) (hP : 0 < Phept t)
    {x y z x' y' z' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (hz' : 1 ≤ z')
    (h : K t x y z = K t x' y' z') :
    y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have ht : |t| < 1 := by rw [abs_of_neg h0]; linarith
  have hyy : y = y' := by
    rcases lt_trichotomy y y' with hlt | he | hgt
    · exact (stage1 h0 ht hP hx hy hz hx' hy' hz' hlt h).elim
    · exact he
    · exact (stage1 h0 ht hP hx' hy' hz' hx hy hz hgt h.symm).elim
  subst hyy
  have hC := C_eq_of_K_eq ht h0.ne hx hy hz hx' hz' h
  rw [C_minmax t x y z, C_minmax t x' y z'] at hC
  have hm1 : 1 ≤ min x z := le_min hx hz
  have hm1' : 1 ≤ min x' z' := le_min hx' hz'
  have hmm : min x z = min x' z' := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (min_le_max : min x z ≤ max x z)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le (min_le_max : min x' z' ≤ max x' z')
    have hB : 1 - C t (min x z) y (max x z) = 1 - C t (min x' z') y (max x' z') := by rw [hC]
    rw [hd, hd', B_eq ht hm1, B_eq ht hm1'] at hB
    rcases lt_trichotomy (min x z) (min x' z') with hlt | he | hgt
    · exact (stage2 ha h0 hP hm1 hy hlt hB).elim
    · exact he
    · exact (stage2 ha h0 hP hm1' hy hgt hB.symm).elim
  rw [← hmm] at hC
  have hMM := C_inj_right ht h0.ne hm1 hy hC
  refine ⟨rfl, ?_⟩
  omega

/-- P szigorúan nő a (-21/50, 0] sávban. -/
lemma Phept_strict {s u : ℝ} (hs : -21 / 50 < s) (hsu : s < u) (hu : u ≤ 0) :
    Phept s < Phept u := by
  have hR := pos_R hs hsu hu
  have e : Phept u - Phept s = (u - s) * (s ^ 5 + s ^ 4 * u + 4 * s ^ 4 + s ^ 3 * u ^ 2 + 4 * s ^ 3 * u +
      6 * s ^ 3 + s ^ 2 * u ^ 3 + 4 * s ^ 2 * u ^ 2 + 6 * s ^ 2 * u + 7 * s ^ 2 + s * u ^ 4 +
      4 * s * u ^ 3 + 6 * s * u ^ 2 + 7 * s * u + 6 * s + u ^ 5 + 4 * u ^ 4 + 6 * u ^ 3 + 7 * u ^ 2 +
      6 * u + 4) := by unfold Phept; ring
  have := mul_pos (sub_pos.mpr hsu) hR
  linarith

/-- **Az élesség.** Van egy t₀ ∈ (-21/50, -2/5), P(t₀) = 0 (t₀ = -r*, r* + 1/r* = 1 + 2cos(π/7)),
amelyre K(t₀; 1, 2, 2) = K(t₀; 3, 2, 3), és minden t₀ < t < 0 esetén K injektív. -/
theorem neg_sharp : ∃ t0 : ℝ, -21 / 50 < t0 ∧ t0 < -2 / 5 ∧ Phept t0 = 0 ∧
    K t0 1 2 2 = K t0 3 2 3 ∧
    ∀ t : ℝ, t0 < t → t < 0 → ∀ {x y z x' y' z' : ℕ}, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      1 ≤ x' → 1 ≤ y' → 1 ≤ z' → K t x y z = K t x' y' z' →
      y = y' ∧ ((x = x' ∧ z = z') ∨ (x = z' ∧ z = x')) := by
  have hc : Continuous Phept := by unfold Phept; fun_prop
  have hlo : Phept (-21 / 50) < 0 := by unfold Phept; norm_num
  have hhi : 0 < Phept (-2 / 5) := by unfold Phept; norm_num
  obtain ⟨t0, ⟨h1, h2⟩, hroot⟩ : (0 : ℝ) ∈ Phept '' Set.Icc (-21 / 50 : ℝ) (-2 / 5) :=
    intermediate_value_Icc (by norm_num) hc.continuousOn ⟨hlo.le, hhi.le⟩
  have h1' : -21 / 50 < t0 := by
    rcases eq_or_lt_of_le h1 with e | e
    · rw [← e] at hroot; linarith
    · exact e
  have h2' : t0 < -2 / 5 := by
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e] at hroot; linarith
    · exact e
  have ht0 : |t0| < 1 := by rw [abs_of_neg (by linarith)]; linarith
  refine ⟨t0, h1', h2', hroot, ?_, ?_⟩
  · unfold K
    have d1 := pos_one_sub_pow ht0 (n := 1 + 2 + 2) (by norm_num)
    have d2 := pos_one_sub_pow ht0 (n := 2) (by norm_num)
    have d3 := pos_one_sub_pow ht0 (n := 3 + 2 + 3) (by norm_num)
    rw [div_eq_div_iff (mul_ne_zero d1.ne' d2.ne') (mul_ne_zero d3.ne' d2.ne')]
    unfold Phept at hroot
    linear_combination ((1 - t0 ^ 2) * t0 ^ 3 * (t0 - 1) ^ 3) * hroot
  · intro t ht1 ht2 x y z x' y' z' hx hy hz hx' hy' hz' h
    have hP : 0 < Phept t := by
      have := Phept_strict h1' ht1 ht2.le
      linarith
    exact neg_sharp_injective (by linarith) ht2 hP hx hy hz hx' hy' hz' h

end KettosviszonyAblak
