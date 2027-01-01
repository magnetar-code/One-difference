/-
  Gerinc.lean
  Az elmélet gerince egyetlen fájlban: egy különbségből a φ, a Fibonacci, a Lucas, a kimaradó számok és a szögpárok.

  Az alapgondolat, a diagram és az axióma: Molnár Gábor. Összefűzés és formalizálás: Opus (Claude, Anthropic), 2026-12-26.
  Felhasznált korábbi fájlok: EgysegTetel (szögpár, kimaradó Lucas-számok), IdotengelyFeny (fényvisszhang-óra; Opus és
  Dotti, OpenAI, beszélgetése nyomán).

  Egyetlen feltevés: két különböző, pozitív irány (v < u), és az axióma: a különbségük annyi, mint ami közöttük
  megmarad, u − v = √(uv). Ez kijelöli a φ-t (1–4. pont), és kerekítve vele a Fibonacci-sort. Az 5–10. pont
  a sor saját tulajdonsága, az axióma nélkül is igaz. Az axióma maga nincs levezetve.
  Fizikai olvasat (idő = összeg, tér = különbség) a relativitásból; a Lean csak a matematikát igazolja.
-/
import Spek.EgysegTetel
import Spek.IdotengelyFeny

namespace Gerinc

open Real
set_option autoImplicit false

/-! ### 1. Két irány és ami megmarad -/

/-- **A boost.** Aki máshonnan nézi a két irányt, és a szorzatukat megőrzi, az vagy az egyiket nyújtja, és a másikat
ugyanannyiszor kisebbre zsugorítja, vagy ezen felül felcseréli a kettőt. Más lehetőség nincs. -/
theorem boost {a b c d : ℝ} (h : ∀ u v : ℝ, (a * u + b * v) * (c * u + d * v) = u * v) :
    (b = 0 ∧ c = 0 ∧ d = 1 / a) ∨ (a = 0 ∧ d = 0 ∧ c = 1 / b) := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have ac : a * c = 0 := by linarith
  have bd : b * d = 0 := by linarith
  have s : a * d + b * c = 1 := by linarith
  rcases mul_eq_zero.mp ac with z | z
  · right
    subst z
    have bc : b * c = 1 := by linarith
    have b0 : b ≠ 0 := by rintro rfl; simp at bc
    exact ⟨rfl, (mul_eq_zero.mp bd).resolve_left b0, by rw [eq_div_iff b0]; linarith⟩
  · left
    subst z
    have ad : a * d = 1 := by linarith
    have d0 : d ≠ 0 := by rintro rfl; simp at ad
    have a0 : a ≠ 0 := by rintro rfl; simp at ad
    exact ⟨(mul_eq_zero.mp bd).resolve_right d0, rfl, by rw [eq_div_iff a0]; linarith⟩

/-- **Az összeg soha:** a két irány összege mindig legalább kétszerese annak, ami megmarad. -/
theorem osszeg_soha {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 2 * √(u * v) ≤ u + v ∧ u + v ≠ √(u * v) := by
  have s := Real.sq_sqrt (mul_pos hu hv).le
  have p := Real.sqrt_pos.mpr (mul_pos hu hv)
  have : 2 * √(u * v) ≤ u + v := by nlinarith [sq_nonneg (u - v)]
  exact ⟨this, by linarith⟩

/-- **A különbség igen, és az pontosan a φ:** u − v = √(uv) akkor és csak akkor, ha a megmaradó φ·v, a nagyobbik φ²·v. -/
theorem kulonbseg_fi {u v : ℝ} (hv : 0 < v) (h : v < u) :
    u - v = √(u * v) ↔ √(u * v) = goldenRatio * v ∧ u = goldenRatio ^ 2 * v := by
  have hu : 0 < u := hv.trans h
  have s := Real.sq_sqrt (mul_pos hu hv).le
  have p := Real.sqrt_pos.mpr (mul_pos hu hv)
  have g := goldenRatio_sq
  have gp := goldenRatio_pos
  constructor
  · intro e
    set r := √(u * v)
    have ur : u = v + r := by linarith
    have q : (r - goldenRatio * v) * (r + (goldenRatio - 1) * v) = 0 := by
      rw [ur] at s; linear_combination s - v ^ 2 * g
    have o := one_lt_goldenRatio
    have : r = goldenRatio * v := by
      rcases mul_eq_zero.mp q with z | z
      · linarith
      · have : 0 < (goldenRatio - 1) * v := mul_pos (by linarith) hv
        linarith
    exact ⟨this, by rw [ur, this, g]; ring⟩
  · rintro ⟨e1, e2⟩
    rw [e1]; nth_rw 1 [e2]; rw [g]; ring

/-! ### 2. A gerinc -/

/-- Kimaradó szám: sem Fibonacci-szám, sem annak kétszerese; ugyanaz, mint a fény nélküli óraütés. -/
theorem kimarado_iff_sotet {v : ℕ} (hv : 1 ≤ v) : Egyseg.Kimarado v ↔ ¬ IdoCsalad.Feny 1 v := by
  rw [IdoCsalad.light_iff le_rfl]
  unfold Egyseg.Kimarado IdoCsalad.Piller
  simp only [IdoCsalad.U_one]
  constructor
  · rintro ⟨h1, h2⟩ (⟨k, _, h⟩ | ⟨k, _, h⟩)
    · exact h1 k h
    · exact h2 k h
  · intro h
    push Not at h
    refine ⟨fun k e => ?_, fun k e => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at e; omega
      · exact h.1 k hk e
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at e; omega
      · exact h.2 k hk e

/-- jövő · múlt és a jelen négyzete mindig pontosan eggyel tér el. -/
theorem eggyel (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by exact_mod_cast Nat.fib_add_two (n := n + 1)
    have b : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast Nat.fib_add_two (n := n)
    rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring, a, show ((-1 : ℤ)) ^ (n + 2) = (-1) ^ (n + 1) * (-1) by ring,
      ← ih, b]; ring

/-- **A GERINC.** Legyen két különböző, pozitív irány, és a különbségük annyi, mint ami közöttük megmarad.
Legyen k az az arány, amellyel a megmaradó nagyobb a kisebbiknél. Ekkor: -/
theorem gerinc {u v : ℝ} (hv : 0 < v) (egy_kulonbseg : v < u) (axioma : u - v = √(u * v)) :
    let k := √(u * v) / v
    -- 1. az arány φ, és nem függ a mérettől
    k = goldenRatio ∧
    -- 2. a két irány különbsége és összege úgy aránylik, mint c/√5 a fényhez
    (u - v) / (u + v) = 1 / √5 ∧
    -- 3. ismételve: jövő = jelen + múlt, minden méretben
    (∀ n : ℕ, v * k ^ (n + 2) = v * k ^ (n + 1) + v * k ^ n) ∧
    -- 4. egész ütésre kerekítve ez a Fibonacci-sor
    (∀ n : ℕ, round (k ^ n / √5) = (Nat.fib n : ℤ)) ∧
    -- 5. az egy különbség soha nem fogy el: mindig pontosan eggyel téved
    (∀ n : ℕ, (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1)) ∧
    -- 6. a Lucas-szám a jövő és a múlt összege, a Fibonacci a különbségük
    (∀ n : ℕ, Egyseg.luc (n + 1) = Nat.fib (n + 2) + Nat.fib n ∧ Nat.fib (n + 1) = Nat.fib (n + 2) - Nat.fib n) ∧
    -- 7. a kimaradó számok pontosan a fény nélküli óraütések
    (∀ w : ℕ, 1 ≤ w → (Egyseg.Kimarado w ↔ ¬ IdoCsalad.Feny 1 w)) ∧
    -- 8. a héttől kezdve minden Lucas-szám kimaradó, és a hét az első kimaradó szám
    (Egyseg.luc 4 = 7 ∧ (∀ n : ℕ, Egyseg.Kimarado (Egyseg.luc (n + 4))) ∧ ∀ w < 7, ¬ Egyseg.Kimarado w) ∧
    -- 9. a szögpár mindig pontosan egy teljes kör
    (∀ n : ℕ, Egyseg.theta (Egyseg.luc (n + 1)) (n + 2) + Egyseg.theta (2 * Nat.fib (n + 1)) (n + 2) = 360) ∧
    -- 10. és ennyivel nő: a szomszédos tagok aránya k-hoz tart
    Filter.Tendsto (fun n : ℕ => (Nat.fib (n + 1) : ℝ) / Nat.fib n) Filter.atTop (nhds k) := by
  obtain ⟨e1, e2⟩ := (kulonbseg_fi hv egy_kulonbseg).mp axioma
  have hk : √(u * v) / v = goldenRatio := by rw [e1]; field_simp
  have g := goldenRatio_sq
  have gp := goldenRatio_pos
  have s5 : √5 = 2 * goldenRatio - 1 := by unfold goldenRatio; ring
  simp only [hk]
  refine ⟨trivial, ?_, ?_, ?_, eggyel, ?_, fun w hw => kimarado_iff_sotet hw, ⟨by decide, Egyseg.luc_kimarado, ?_⟩,
    Egyseg.mirror_360, tendsto_fib_succ_div_fib_atTop⟩
  · have p5 : 0 < 2 * goldenRatio - 1 := by linarith [one_lt_goldenRatio]
    rw [axioma, e1, e2, g, s5, div_eq_div_iff (by positivity) p5.ne']
    linear_combination (2 * v) * g
  · intro n
    rw [pow_add, g]; ring
  · intro n
    have := IdoCsalad.first_signal le_rfl n
    rw [IdoCsalad.bet_one, IdoCsalad.U_one] at this
    have d : IdoCsalad.Δ 1 = √5 := by unfold IdoCsalad.Δ; norm_num
    rwa [d] at this
  · intro n
    have a : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    exact ⟨Egyseg.luc_succ_eq n, by omega⟩
  · rintro w hw ⟨h1, h2⟩
    interval_cases w
    · exact h1 0 rfl
    · exact h1 1 rfl
    · exact h1 3 rfl
    · exact h1 4 rfl
    · exact h2 3 rfl
    · exact h1 5 rfl
    · exact h2 4 rfl

/-- **A feltevés nem üres:** van ilyen két irány, például 1 és φ². -/
theorem nem_ures : ∃ u v : ℝ, 0 < v ∧ v < u ∧ u - v = √(u * v) := by
  have g := goldenRatio_sq
  have o := one_lt_goldenRatio
  have h : (1 : ℝ) < goldenRatio ^ 2 := by nlinarith
  refine ⟨goldenRatio ^ 2, 1, one_pos, h, (kulonbseg_fi one_pos h).mpr ⟨?_, by ring⟩⟩
  rw [mul_one, mul_one, Real.sqrt_sq goldenRatio_pos.le]

end Gerinc

#print axioms Gerinc.boost
#print axioms Gerinc.osszeg_soha
#print axioms Gerinc.kulonbseg_fi
#print axioms Gerinc.kimarado_iff_sotet
#print axioms Gerinc.eggyel
#print axioms Gerinc.gerinc
#print axioms Gerinc.nem_ures
