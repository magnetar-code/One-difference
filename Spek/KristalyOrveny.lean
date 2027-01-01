/-
  KristalyOrveny.lean
  „Kristály és örvény”: a régi (örvény) és az új (kristály) Molnár-diagram négy pontos hídja.
  Kiinduló megfigyelés: Molnár Gábor (a régi diagram örvényszerű, az új kristályszerű, a kettő egy).
  A hidakat ChatGPT (GPT-6) vezette le (Drive 04, 2026-12-17); Opus ellenőrizte és formalizálta.

  Jelölés: F = Nat.fib, L(n) = 2F(n+1) − F(n) (Lucas), φ, ψ = −1/φ.
  m-edik fordulat: F(m) ≤ v < F(m+1), szöge (fordulatban) x = (v − F(m))/F(m−1).

  1. híd  `correction_is_lucas_zigzag`: az új diagram maradék-élének szögkorrekciója a régi
     Lucas-cikcakk szorzata:  y − (φ^k·x − φ) = (F(k)·x − 1)·δL(a),
     ahol δL(a) = θ(L(a))/2π − 1/φ = ψ^a/F(a) (`deltaL_eq`) a régi diagram Lucas-szögének
     eltérése a határsugártól (`lucas_turn`: L(a) a saját fordulatán F(a−1) helyen áll).
  2. híd  `twoF_lucas_mirror`, `twoF_lucas_time`: n = k + 3, m = n + 1 = k + 4.
     2F(n) + L(n) = F(n+3); 2F(n) a fordulat F(m−3), L(n) az F(m−2) helyén áll (a tükör–idő
     tétel belső sávjának két széle), egymás tükörképei; és ha H a fordulaton a zárt alakot követi
     (`EgysegTetel.lean`, XIV. rész), akkor H(2F(n)) + H(L(n)) = F(n+3) − 4n + 4 és
     H(L(n)) − H(2F(n)) = F(n−3)  (az utóbbi a P4, `Kenyszer.lean`).
     Feltétel nélkül: `twoF_lucas_time_Hc`, a kimaradó számokat számláló H-ra; ehhez a fájl végén
     átvettük az `EgysegTetel.lean` XIV. részét (`Kimarado`, `Hc`, `Hc_closed`).
  3. híd  `node_family`, `node_family_lucas`: k = c + 1 ≥ 3, ℓ = l + 1 ≥ 2, j = l·k, m = j + k + 1.
     u = F(j+k)/F(k) egész, vezető Zeckendorf-tagja F(j+1) = F(m−k), és a két szög pontosan
     x = 1/F(k), y = F(k−1)/F(k) (m-től függetlenül); a korrekció F(k)·x − 1 = 0.
     ℓ = 2-re u = L(k): az él F(2k+1) + L(k) → L(k)  (pl. 100 → 11, `example_100_11`).
  4. híd  `step_shear`: a Zeckendorf-eltolás szögnyírása, m = n + 1:
     Σ F(j+1)/F(n+1) − Σ F(j)/F(n) = Σ (−1)^j F(n−j) / (F(n+1)·F(n))   (d'Ocagne, `docagne`);
     pl. 10 → 16: −1/40 fordulat = −9° (`example_10_16`).

  Fordítás: `lake env lean KristalyOrveny.lean` (csak `import Mathlib`).
  Lean 4.37.0-rc2, Mathlib 52e777f; csak a három alapaxióma.
  Opus (Claude Opus 5.5), Opus_R16, 2026-12-17. Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Mathlib

namespace KristalyOrveny

open Real
open scoped goldenRatio

/-- Lucas-számok: L(n) = 2F(n+1) − F(n)  (L 0 = 2, L 1 = 1, L 5 = 11). -/
def lucas (n : ℕ) : ℕ := 2 * Nat.fib (n + 1) - Nat.fib n

lemma lucas_succ (c : ℕ) : lucas (c + 1) = Nat.fib c + Nat.fib (c + 2) := by
  unfold lucas
  have h : Nat.fib (c + 2) = Nat.fib c + Nat.fib (c + 1) := Nat.fib_add_two
  rw [show c + 1 + 1 = c + 2 by ring]
  omega

lemma fib_pos_real {a : ℕ} (ha : 1 ≤ a) : (0 : ℝ) < Nat.fib a := by
  exact_mod_cast Nat.fib_pos.mpr (by omega)

/-! ## 1. híd: a szívív-korrekció a Lucas-cikcakk szorzata -/

/-- F(a+k) = φ^k·F(a) + ψ^a·F(k)  (Binet; ugyanaz, mint `SzivivSzog.fib_add_binet`). -/
theorem fib_add_binet (a k : ℕ) :
    (Nat.fib (a + k) : ℝ) = φ ^ k * Nat.fib a + ψ ^ a * Nat.fib k := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [coe_fib_eq, coe_fib_eq, coe_fib_eq]
  field_simp
  ring

/-- A maradék szöge pontosan (ugyanaz, mint `SzivivSzog.remainder_angle`). -/
theorem remainder_angle {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (u : ℝ) :
    (u - Nat.fib (a + 1)) / Nat.fib a =
      φ ^ k * (u / Nat.fib (a + k)) - φ +
        ψ ^ a * (Nat.fib k * (u / Nat.fib (a + k)) - 1) / Nat.fib a := by
  have hA := (fib_pos_real ha).ne'
  have hAK := (fib_pos_real (a := a + k) (by omega)).ne'
  have e1 := fib_add_binet a k
  have e2 := fib_add_binet a 1
  simp only [pow_one, Nat.fib_one, Nat.cast_one, mul_one] at e2
  rw [e2]
  field_simp
  rw [e1]
  ring

/-- A régi diagram: L(c+1) a [F(c+2), F(c+3)) fordulaton áll, F(c) helyen (c ≥ 2). -/
theorem lucas_turn {c : ℕ} (hc : 2 ≤ c) :
    Nat.fib (c + 2) ≤ lucas (c + 1) ∧ lucas (c + 1) < Nat.fib (c + 3) ∧
      lucas (c + 1) - Nat.fib (c + 2) = Nat.fib c := by
  rw [lucas_succ]
  have h3 : Nat.fib (c + 3) = Nat.fib (c + 1) + Nat.fib (c + 2) := Nat.fib_add_two
  have hlt : Nat.fib c < Nat.fib (c + 1) := Nat.fib_lt_fib_succ hc
  omega

/-- A régi Lucas-szög eltérése a határsugártól (fordulatban): δL(a) = (L(a) − F(a+1))/F(a) − 1/φ. -/
noncomputable def deltaL (a : ℕ) : ℝ := ((lucas a : ℝ) - Nat.fib (a + 1)) / Nat.fib a - φ⁻¹

/-- δL(a) = ψ^a / F(a)  (a ≥ 1). -/
theorem deltaL_eq (c : ℕ) : deltaL (c + 1) = ψ ^ (c + 1) / Nat.fib (c + 1) := by
  unfold deltaL
  have hA := (fib_pos_real (a := c + 1) (by omega)).ne'
  have hL : (lucas (c + 1) : ℝ) = Nat.fib c + Nat.fib (c + 2) := by
    rw [lucas_succ]; push_cast; ring
  have h2 : (Nat.fib (c + 2) : ℝ) = Nat.fib c + Nat.fib (c + 1) := by
    exact_mod_cast Nat.fib_add_two
  have hpsi := goldenConj_mul_fib_succ_add_fib c
  rw [hL, show c + 1 + 1 = c + 2 by ring, h2, inv_goldenRatio]
  generalize ψ = p at hpsi ⊢
  generalize p ^ (c + 1) = q at hpsi ⊢
  rw [eq_div_iff hA]
  have hc : ((Nat.fib c : ℝ) + (Nat.fib c + Nat.fib (c + 1)) - (Nat.fib c + Nat.fib (c + 1))) /
      Nat.fib (c + 1) * Nat.fib (c + 1) = Nat.fib c := by
    rw [div_mul_cancel₀ _ hA]; ring
  linear_combination hc + hpsi

/-- **1. híd.** Az új diagram maradék-élének szögkorrekciója pontosan a régi Lucas-cikcakk
szorzata: y − (φ^k·x − φ) = (F(k)·x − 1)·δL(a), ahol x = u/F(a+k), y = (u − F(a+1))/F(a). -/
theorem correction_is_lucas_zigzag {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (u : ℝ) :
    (u - Nat.fib (a + 1)) / Nat.fib a - (φ ^ k * (u / Nat.fib (a + k)) - φ) =
      (Nat.fib k * (u / Nat.fib (a + k)) - 1) * deltaL a := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [remainder_angle ha k u, deltaL_eq]
  ring

/-! ## 2. híd: a 2F–Lucas tükörpár a tükör–idő sáv két széle -/

/-- n = k + 3, m = k + 4: 2F(n) és L(n) helye a fordulaton F(m−3) és F(m−2), egymás tükörképei
(R(v) = F(m+2) − v), és 2F(n) + L(n) = F(n+3). -/
theorem twoF_lucas_mirror (k : ℕ) :
    2 * Nat.fib (k + 3) = Nat.fib (k + 4) + Nat.fib (k + 1) ∧
    lucas (k + 3) = Nat.fib (k + 4) + Nat.fib (k + 2) ∧
    2 * Nat.fib (k + 3) + lucas (k + 3) = Nat.fib (k + 6) ∧
    Nat.fib (k + 6) - 2 * Nat.fib (k + 3) = lucas (k + 3) ∧
    lucas (k + 3) < Nat.fib (k + 5) := by
  have hL := lucas_succ (k + 2)
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have hlt : Nat.fib (k + 2) < Nat.fib (k + 3) := Nat.fib_lt_fib_succ (by omega)
  rw [show k + 2 + 1 = k + 3 by ring, show k + 2 + 2 = k + 4 by ring] at hL
  omega

/-- **2. híd, idő.** Ha H a fordulaton a zárt alakot követi, akkor (n = k + 3)
H(2F(n)) + H(L(n)) = F(n+3) − 4n + 4  és  H(L(n)) − H(2F(n)) = F(n−3). -/
theorem twoF_lucas_time (H : ℕ → ℤ) (k : ℕ)
    (hH : ∀ v : ℕ, Nat.fib (k + 4) ≤ v → v < Nat.fib (k + 5) →
      H v = (v : ℤ) - 2 * ((k : ℤ) + 4) + 5 - (if 2 * Nat.fib (k + 3) ≤ v then 1 else 0)) :
    H (2 * Nat.fib (k + 3)) + H (lucas (k + 3)) = (Nat.fib (k + 6) : ℤ) - 4 * ((k : ℤ) + 3) + 4 ∧
    H (lucas (k + 3)) - H (2 * Nat.fib (k + 3)) = Nat.fib k := by
  obtain ⟨e1, e2, e3, -, e5⟩ := twoF_lucas_mirror k
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have hlt : Nat.fib (k + 3) < Nat.fib (k + 4) := Nat.fib_lt_fib_succ (by omega)
  have hA := hH (2 * Nat.fib (k + 3)) (by omega) (by omega)
  have hB := hH (lucas (k + 3)) (by omega) e5
  simp only [le_refl, ↓reduceIte] at hA
  simp only [show 2 * Nat.fib (k + 3) ≤ lucas (k + 3) by omega, ↓reduceIte] at hB
  push_cast at hA hB
  rw [hA, hB]
  constructor
  · have : ((2 * Nat.fib (k + 3) + lucas (k + 3) : ℕ) : ℤ) = Nat.fib (k + 6) := by rw [e3]
    push_cast at this
    linarith
  · have : (lucas (k + 3) : ℤ) = 2 * Nat.fib (k + 3) + Nat.fib k := by
      have : lucas (k + 3) = 2 * Nat.fib (k + 3) + Nat.fib k := by omega
      rw [this]; push_cast; ring
    linarith

/-! ## 3. híd: végtelen szögilleszkedési csomópontcsalád -/

/-- **3. híd.** k = c + 1 ≥ 3, ℓ = l + 1 ≥ 2, j = l·k. Az u = F(j+k)/F(k) egész, vezető
Zeckendorf-tagja F(j+1) (F(j+1) ≤ u < F(j+2)), és a két szög pontosan
x = u/F(j+k) = 1/F(k), y = (u − F(j+1))/F(j) = F(k−1)/F(k); a korrekció F(k)·x − 1 = 0. -/
theorem node_family (c l : ℕ) (hc : 2 ≤ c) (hl : 1 ≤ l) :
    let k := c + 1
    let j := l * k
    let u := Nat.fib (j + k) / Nat.fib k
    u * Nat.fib k = Nat.fib (j + k) ∧
    Nat.fib (j + 1) ≤ u ∧ u < Nat.fib (j + 2) ∧
    (u : ℝ) / Nat.fib (j + k) = 1 / Nat.fib k ∧
    ((u : ℝ) - Nat.fib (j + 1)) / Nat.fib j = Nat.fib c / Nat.fib k ∧
    (Nat.fib k : ℝ) * ((u : ℝ) / Nat.fib (j + k)) - 1 = 0 := by
  intro k j u
  have hk0 : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  have hj1 : 1 ≤ j := by
    show 1 ≤ l * (c + 1); nlinarith
  have hj0 : 0 < Nat.fib j := Nat.fib_pos.mpr (by omega)
  -- F(k) | F(j) és F(k) | F(j+k)
  have dj : Nat.fib k ∣ Nat.fib j := Nat.isDvdSequence_fib _ _ (Dvd.intro_left l rfl)
  obtain ⟨q, hq⟩ := dj
  -- F(j + c + 1) = F(j)·F(c) + F(j+1)·F(c+1)
  have hadd : Nat.fib (j + k) = Nat.fib j * Nat.fib c + Nat.fib (j + 1) * Nat.fib k := by
    show Nat.fib (j + c + 1) = _
    exact Nat.fib_add j c
  have hdiv : Nat.fib k ∣ Nat.fib (j + k) := ⟨q * Nat.fib c + Nat.fib (j + 1), by
    rw [hadd, hq]; ring⟩
  have hu : u * Nat.fib k = Nat.fib (j + k) := Nat.div_mul_cancel hdiv
  have hu2 : u = q * Nat.fib c + Nat.fib (j + 1) := by
    apply Nat.eq_of_mul_eq_mul_right hk0
    rw [hu, hadd, hq]; ring
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  have hck : Nat.fib c < Nat.fib k := Nat.fib_lt_fib_succ hc
  have hj2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  have hlt : q * Nat.fib c < q * Nat.fib k := Nat.mul_lt_mul_of_pos_left hck hq0
  have hkR : (0 : ℝ) < Nat.fib k := by exact_mod_cast hk0
  have hjR : (0 : ℝ) < Nat.fib j := by exact_mod_cast hj0
  have hjkR : (0 : ℝ) < Nat.fib (j + k) := fib_pos_real (by omega)
  have huR : (u : ℝ) * Nat.fib k = Nat.fib (j + k) := by exact_mod_cast hu
  have hu2R : (u : ℝ) = q * Nat.fib c + Nat.fib (j + 1) := by exact_mod_cast hu2
  have hqR : (Nat.fib j : ℝ) = Nat.fib k * q := by exact_mod_cast hq
  have hx : (u : ℝ) / Nat.fib (j + k) = 1 / Nat.fib k := by
    rw [div_eq_div_iff hjkR.ne' hkR.ne']; linarith
  refine ⟨hu, by omega, by rw [hu2, hj2, hq]; linarith, hx, ?_, ?_⟩
  · have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [hu2R, hqR, div_eq_div_iff (by positivity) hkR.ne']; ring
  · rw [hx, mul_one_div_cancel hkR.ne']; ring

/-- ℓ = 2: u = L(k), az él F(2k+1) + L(k) → L(k)  (k = c + 1 ≥ 3). -/
theorem node_family_lucas (c : ℕ) :
    Nat.fib ((c + 1) + (c + 1)) / Nat.fib (c + 1) = lucas (c + 1) := by
  have hk0 : 0 < Nat.fib (c + 1) := Nat.fib_pos.mpr (by omega)
  have hadd : Nat.fib ((c + 1) + c + 1) =
      Nat.fib (c + 1) * Nat.fib c + Nat.fib (c + 1 + 1) * Nat.fib (c + 1) := Nat.fib_add (c + 1) c
  rw [show (c + 1) + (c + 1) = (c + 1) + c + 1 by ring, hadd, lucas_succ,
    show c + 1 + 1 = c + 2 by ring]
  rw [show Nat.fib (c + 1) * Nat.fib c + Nat.fib (c + 2) * Nat.fib (c + 1) =
    (Nat.fib c + Nat.fib (c + 2)) * Nat.fib (c + 1) by ring]
  exact Nat.mul_div_cancel _ hk0

/-- Példa: k = 5: F(11) + L(5) = 100, L(5) = 11 (100 → 11; 72° és 216°). -/
theorem example_100_11 : Nat.fib 11 + lucas 5 = 100 ∧ lucas 5 = 11 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## 4. híd: a Zeckendorf-eltolás szögnyírása -/

/-- d'Ocagne: F(a+j)·F(j+1) − F(a+j+1)·F(j) = (−1)^j·F(a). -/
theorem docagne (a j : ℕ) :
    (Nat.fib (a + j) : ℤ) * Nat.fib (j + 1) - Nat.fib (a + j + 1) * Nat.fib j =
      (-1) ^ j * Nat.fib a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (Nat.fib (j + 2) : ℤ) = Nat.fib j + Nat.fib (j + 1) := by
      exact_mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (a + j + 2) : ℤ) = Nat.fib (a + j) + Nat.fib (a + j + 1) := by
      exact_mod_cast Nat.fib_add_two
    rw [show a + (j + 1) = a + j + 1 by ring, show a + j + 1 + 1 = a + j + 2 by ring,
      show j + 1 + 1 = j + 2 by ring, h1, h2, pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma docagne_real (n j : ℕ) (h : j ≤ n) :
    (Nat.fib (j + 1) : ℝ) * Nat.fib n - Nat.fib (n + 1) * Nat.fib j =
      (-1) ^ j * Nat.fib (n - j) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + j := ⟨n - j, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) (docagne a j)
  push_cast at h2
  linarith

/-- **4. híd.** v = F(n+1) + Σ_{j∈J} F(j), S(v) = F(n+2) + Σ_{j∈J} F(j+1) (m = n + 1):
x(S(v)) − x(v) = Σ (−1)^j F(n−j) / (F(n+1)·F(n)). (A Zeckendorf-feltétel nem is kell, csak j ≤ n.) -/
theorem step_shear (n : ℕ) (hn : 1 ≤ n) (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ n) :
    (∑ j ∈ J, (Nat.fib (j + 1) : ℝ)) / Nat.fib (n + 1) - (∑ j ∈ J, (Nat.fib j : ℝ)) / Nat.fib n =
      (∑ j ∈ J, (-1 : ℝ) ^ j * Nat.fib (n - j)) / (Nat.fib (n + 1) * Nat.fib n) := by
  have hA := (fib_pos_real hn).ne'
  have hB := (fib_pos_real (a := n + 1) (by omega)).ne'
  rw [div_sub_div _ _ hB hA]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← docagne_real n j (hJ j hj)]

/-- Példa: 10 = F(6) + F(3) → S(10) = F(7) + F(4) = 16; a szögkülönbség −1/40 fordulat = −9°. -/
theorem example_10_16 :
    ((16 : ℝ) - Nat.fib 7) / Nat.fib 6 - ((10 : ℝ) - Nat.fib 6) / Nat.fib 5 = -1 / 40 ∧
    ((16 : ℝ) - Nat.fib 7) / Nat.fib 6 - ((10 : ℝ) - Nat.fib 6) / Nat.fib 5 =
      (∑ j ∈ ({3} : Finset ℕ), (-1 : ℝ) ^ j * Nat.fib (5 - j)) / (Nat.fib 6 * Nat.fib 5) := by
  have e5 : Nat.fib 5 = 5 := by decide
  have e6 : Nat.fib 6 = 8 := by decide
  have e7 : Nat.fib 7 = 13 := by decide
  have e2 : Nat.fib 2 = 1 := by decide
  simp only [e5, e6, e7, Finset.sum_singleton, show 5 - 3 = 2 by rfl, e2]
  norm_num

/-! ## Az idő-tengely zárt alakja (átvéve: `EgysegTetel.lean`, XIV. rész) és a 2. tétel feltétel nélkül

Az alábbi definíciók és lemmák az `EgysegTetel.lean` XIV. részéből valók (csak a jelölés más: fib helyett Nat.fib)
(ott `Egyseg.Kimarado`, `Egyseg.Hc`, `Egyseg.Hc_closed`); ide azért kerültek át, hogy a
2. tétel (`twoF_lucas_time`) feltétel nélkül, ugyanebben a fájlban álljon:
`twoF_lucas_time_Hc`.  H(v) a v-ig (v-t is beleértve) terjedő kimaradó számok száma
(sem Fibonacci-szám, sem egy Fibonacci-szám kétszerese). -/

section Kimaradok
open Classical

/-- Kimaradó szám: sem Fibonacci-szám, sem egy Fibonacci-szám kétszerese. -/
def Kimarado (v : ℕ) : Prop := (∀ m, Nat.fib m ≠ v) ∧ (∀ m, 2 * Nat.fib m ≠ v)

/-- A v-nél kisebb kimaradó számok száma. -/
noncomputable def Kc (N : ℕ) : ℕ := ((Finset.range N).filter Kimarado).card

/-- Az idő-tengely magassága: a v-ig terjedő kimaradó számok száma. -/
noncomputable def Hc (v : ℕ) : ℕ := Kc (v + 1)

lemma Kc_add (a b : ℕ) (h : a ≤ b) :
    Kc b = Kc a + ((Finset.Ico a b).filter Kimarado).card := by
  unfold Kc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) h, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 a b)

/-- Az m = t+4-edik fordulaton csak a Fibonacci-szám és a kettőzés nem kimaradó. -/
lemma turn_nonK (t u : ℕ) (h1 : Nat.fib (t + 4) ≤ u) (h2 : u < Nat.fib (t + 5)) :
    ¬ Kimarado u ↔ u = Nat.fib (t + 4) ∨ u = 2 * Nat.fib (t + 3) := by
  have e4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
  have e5 : Nat.fib (t + 5) = Nat.fib (t + 3) + Nat.fib (t + 4) := Nat.fib_add_two
  have l23 : Nat.fib (t + 2) < Nat.fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  have l34 : Nat.fib (t + 3) < Nat.fib (t + 4) := Nat.fib_lt_fib_succ (by omega)
  constructor
  · intro hK
    rw [Kimarado, not_and_or] at hK
    push Not at hK
    rcases hK with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rcases Nat.lt_or_ge m (t + 4) with h | h
      · have := Nat.fib_mono (show m ≤ t + 3 by omega); omega
      · rcases Nat.lt_or_ge m (t + 5) with h' | h'
        · have hm' : m = t + 4 := by omega
          subst hm'; omega
        · have := Nat.fib_mono h'; omega
    · right
      rcases Nat.lt_or_ge m (t + 3) with h | h
      · have := Nat.fib_mono (show m ≤ t + 2 by omega); omega
      · rcases Nat.lt_or_ge m (t + 4) with h' | h'
        · have hm' : m = t + 3 := by omega
          subst hm'; omega
        · have := Nat.fib_mono h'; omega
  · rintro (rfl | rfl)
    · exact fun hK => hK.1 (t + 4) rfl
    · exact fun hK => hK.2 (t + 3) rfl

/-- Egy fordulat eleje: [F(m), v] kimaradó számai (m = t + 4, v a fordulaton). -/
lemma turn_count (t v : ℕ) (h1 : Nat.fib (t + 4) ≤ v) (h2 : v < Nat.fib (t + 5)) :
    ((Finset.Ico (Nat.fib (t + 4)) (v + 1)).filter Kimarado).card + 1 +
      (if 2 * Nat.fib (t + 3) ≤ v then 1 else 0) + Nat.fib (t + 4) = v + 1 := by
  have hset : (Finset.Ico (Nat.fib (t + 4)) (v + 1)).filter Kimarado =
      ((Finset.Ico (Nat.fib (t + 4)) (v + 1)).erase (Nat.fib (t + 4))).erase
        (2 * Nat.fib (t + 3)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, hK⟩
      have hnot : ¬ (u = Nat.fib (t + 4) ∨ u = 2 * Nat.fib (t + 3)) := fun h =>
        ((turn_nonK t u hu1 (by omega)).mpr h) hK
      push Not at hnot
      exact ⟨hnot.2, hnot.1, hu1, hu2⟩
    · rintro ⟨hq, hp, hu1, hu2⟩
      refine ⟨⟨hu1, hu2⟩, ?_⟩
      by_contra hK
      rcases (turn_nonK t u hu1 (by omega)).mp hK with h | h
      · exact hp h
      · exact hq h
  have e4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
  have l23 : Nat.fib (t + 2) < Nat.fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  rw [hset, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite, Nat.card_Ico]
  simp only [Finset.mem_erase, Finset.mem_Ico]
  split_ifs <;> omega

/-- Fordulatonként F(m−1) − 2 kimaradó szám (m = t + 4 ≥ 4). -/
theorem turn_lift (t : ℕ) :
    ((Finset.Ico (Nat.fib (t + 4)) (Nat.fib (t + 5))).filter Kimarado).card + 2 =
      Nat.fib (t + 3) := by
  have e5 : Nat.fib (t + 5) = Nat.fib (t + 3) + Nat.fib (t + 4) := Nat.fib_add_two
  have e4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
  have l23 : Nat.fib (t + 2) < Nat.fib (t + 3) := Nat.fib_lt_fib_succ (by omega)
  have p2 : 0 < Nat.fib (t + 2) := Nat.fib_pos.mpr (by omega)
  have hc := turn_count t (Nat.fib (t + 5) - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hc
  split_ifs at hc <;> omega

/-- Kc(F(m)) = F(m) − 2m + 5 (m = t + 4). -/
theorem Kc_fib : ∀ t : ℕ, Kc (Nat.fib (t + 4)) + 2 * t + 3 = Nat.fib (t + 4)
  | 0 => by
    have f4 : Nat.fib 4 = 3 := by decide
    have h0 : Kc (Nat.fib 4) = 0 := by
      unfold Kc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      rw [Finset.mem_range, f4] at hu
      interval_cases u
      · exact fun h => h.1 0 rfl
      · exact fun h => h.1 1 rfl
      · exact fun h => h.1 3 rfl
    show Kc (Nat.fib 4) + 2 * 0 + 3 = Nat.fib 4
    rw [h0, f4]
  | (t + 1) => by
    have ih := Kc_fib t
    have hadd := Kc_add (Nat.fib (t + 4)) (Nat.fib (t + 5)) (Nat.fib_mono (by omega))
    have hl := turn_lift t
    have e5 : Nat.fib (t + 5) = Nat.fib (t + 3) + Nat.fib (t + 4) := Nat.fib_add_two
    show Kc (Nat.fib (t + 5)) + 2 * (t + 1) + 3 = Nat.fib (t + 5)
    omega

/-- A kimaradó számok zárt alakja (`EgysegTetel.lean`, `Hc_closed`). Ha v az m = t+4-edik
fordulaton áll: H(v) = v − 2m + 5 − [v ≥ 2F(m−1)]. -/
theorem Hc_closed (t v : ℕ) (h1 : Nat.fib (t + 4) ≤ v) (h2 : v < Nat.fib (t + 5)) :
    Hc v + 2 * (t + 4) + (if 2 * Nat.fib (t + 3) ≤ v then 1 else 0) = v + 5 := by
  unfold Hc
  have hk := Kc_add (Nat.fib (t + 4)) (v + 1) (by omega)
  have hb := Kc_fib t
  have hc := turn_count t v h1 h2
  split_ifs at hc ⊢ <;> omega

/-- **2. tétel, feltétel nélkül.** A kimaradó számokat számláló H-ra (n = k + 3):
H(2F(n)) + H(L(n)) = F(n+3) − 4n + 4 és H(L(n)) − H(2F(n)) = F(n−3). -/
theorem twoF_lucas_time_Hc (k : ℕ) :
    (Hc (2 * Nat.fib (k + 3)) : ℤ) + Hc (lucas (k + 3)) =
        (Nat.fib (k + 6) : ℤ) - 4 * ((k : ℤ) + 3) + 4 ∧
      (Hc (lucas (k + 3)) : ℤ) - Hc (2 * Nat.fib (k + 3)) = Nat.fib k := by
  apply twoF_lucas_time (fun v => (Hc v : ℤ)) k
  intro v h1 h2
  have h := Hc_closed k v h1 h2
  split_ifs at h ⊢ <;> omega

end Kimaradok

end KristalyOrveny

#print axioms KristalyOrveny.correction_is_lucas_zigzag
#print axioms KristalyOrveny.twoF_lucas_time
#print axioms KristalyOrveny.twoF_lucas_time_Hc
#print axioms KristalyOrveny.Hc_closed
#print axioms KristalyOrveny.node_family
#print axioms KristalyOrveny.node_family_lucas
#print axioms KristalyOrveny.step_shear
#print axioms KristalyOrveny.example_100_11
#print axioms KristalyOrveny.example_10_16
