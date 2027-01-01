/-
  A 12. tétel valós szorzóra (a szorzók sugarai a Molnár-diagramon), A2 feladat.
  Készítette: Molnár Gábor és Opus (Claude Opus 5.5), 2026-12-14.
  Lean 4.37.0-rc2 + Mathlib 52e777f.

  A diagram: a v valós szám az m-edik fordulaton áll, ha F(m) ≤ v < F(m+1),
  és a szöge θ = 360°·(v − F(m))/F(m−1) (a fordulat hossza F(m+1) − F(m) = F(m−1)).
  Egész v-re ez pontosan az EgysegTetel.lean `OnTurn` és `theta` definíciója.

  A cikk 12. tétele: ha k > 0 valós, nem φ egész kitevős hatványa, és φʲ < k < φʲ⁺¹
  (j egész, lehet 0 vagy negatív is), akkor elég nagy n-re k·F(n) az
  [F(n+j), F(n+j+1)) fordulaton áll, és a szöge 360°·(k − φʲ)/φʲ⁻¹-hez tart.

  Hogy ne kelljen negatív indexet használni, a tételt két természetes számmal írjuk:
  j = a + 1 − b. Ekkor a feltétel φᵃ⁺¹ < k·φᵇ < φᵃ⁺², a szám k·F(n+b), a fordulat
  az (n+a+1)-edik. Minden egész j így írható (a 4. részben ezt meg is mutatjuk).
-/
import Mathlib

open Filter Topology Real

namespace SzorzoValos

/-- A v valós szám az m-edik fordulaton áll: F(m) ≤ v < F(m+1). -/
def OnTurnR (v : ℝ) (m : ℕ) : Prop := (Nat.fib m : ℝ) ≤ v ∧ v < Nat.fib (m + 1)

/-- A v szöge az m-edik fordulaton: 360°·(v − F(m))/F(m−1). -/
noncomputable def thetaR (v : ℝ) (m : ℕ) : ℝ := 360 * (v - Nat.fib m) / Nat.fib (m - 1)

/-! ## 1. F(n+i)/F(n) → φⁱ -/

theorem tendsto_fib_add_div (i : ℕ) :
    Tendsto (fun n : ℕ => (Nat.fib (n + i) : ℝ) / Nat.fib n) atTop (𝓝 (goldenRatio ^ i)) := by
  induction i with
  | zero =>
    have h : (fun n : ℕ => (Nat.fib (n + 0) : ℝ) / Nat.fib n) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hf : (Nat.fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
      simp [hf]
    rw [pow_zero]
    exact (tendsto_congr' h).mpr tendsto_const_nhds
  | succ i ih =>
    have hr : Tendsto (fun n : ℕ => (Nat.fib (n + i + 1) : ℝ) / Nat.fib (n + i))
        atTop (𝓝 goldenRatio) :=
      tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat i)
    have hp := hr.mul ih
    rw [pow_succ, mul_comm]
    refine (tendsto_congr' ?_).mp hp
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (Nat.fib (n + i) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
    rw [show n + (i + 1) = n + i + 1 by ring]
    field_simp

/-! ## 2. A 12. tétel valós szorzóra -/

/-- **12. tétel, valós k.** Ha φᵃ⁺¹ < k·φᵇ < φᵃ⁺² (vagyis φʲ < k < φʲ⁺¹, j = a + 1 − b),
    akkor elég nagy n-re k·F(n+b) az (n+a+1)-edik fordulaton áll, és a szöge
    360°·(k·φᵇ − φᵃ⁺¹)/φᵃ-hoz tart (ez ugyanaz, mint 360°·(k − φʲ)/φʲ⁻¹). -/
theorem szorzo_sugar_valos (k : ℝ) (a b : ℕ)
    (h1 : goldenRatio ^ (a + 1) < k * goldenRatio ^ b)
    (h2 : k * goldenRatio ^ b < goldenRatio ^ (a + 2)) :
    (∀ᶠ n in atTop, OnTurnR (k * Nat.fib (n + b)) (n + a + 1)) ∧
    Tendsto (fun n => thetaR (k * Nat.fib (n + b)) (n + a + 1)) atTop
      (𝓝 (360 * (k * goldenRatio ^ b - goldenRatio ^ (a + 1)) / goldenRatio ^ a)) := by
  have ra1 := tendsto_fib_add_div (a + 1)
  have ra2 := tendsto_fib_add_div (a + 2)
  have ra := tendsto_fib_add_div a
  have rb := (tendsto_fib_add_div b).const_mul k
  refine ⟨?_, ?_⟩
  · filter_upwards [ra1.eventually_lt rb h1, rb.eventually_lt ra2 h2,
      eventually_ge_atTop 1] with n hn1 hn2 hn
    have hf : (0 : ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hn
    have e1 : (Nat.fib (n + (a + 1)) : ℝ) < k * Nat.fib (n + b) := by
      have := mul_lt_mul_of_pos_right hn1 hf
      rwa [div_mul_cancel₀ _ hf.ne', mul_assoc, div_mul_cancel₀ _ hf.ne'] at this
    have e2 : k * (Nat.fib (n + b) : ℝ) < Nat.fib (n + (a + 2)) := by
      have := mul_lt_mul_of_pos_right hn2 hf
      rwa [div_mul_cancel₀ _ hf.ne', mul_assoc, div_mul_cancel₀ _ hf.ne'] at this
    refine ⟨?_, ?_⟩
    · rw [show n + a + 1 = n + (a + 1) by ring]; exact e1.le
    · rw [show n + a + 1 + 1 = n + (a + 2) by ring]; exact e2
  · have hφ : goldenRatio ^ a ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
    have lim := ((rb.sub ra1).div ra hφ).const_mul 360
    rw [show 360 * ((k * goldenRatio ^ b - goldenRatio ^ (a + 1)) / goldenRatio ^ a) =
      360 * (k * goldenRatio ^ b - goldenRatio ^ (a + 1)) / goldenRatio ^ a by ring] at lim
    refine (tendsto_congr' ?_).mp lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hf : (Nat.fib n : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
    have hfa : (Nat.fib (n + a) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
    unfold thetaR
    rw [show n + a + 1 - 1 = n + a by omega, show n + a + 1 = n + (a + 1) by ring]
    simp only [Pi.div_apply]
    field_simp

/-! ## 3. Egész k: a régi alak ennek speciális esete (b = 0) -/

/-- Az egész k-ra szóló 12. tétel (EgysegTetel.lean, `multiplier_ray`) a b = 0 eset. -/
theorem szorzo_sugar_egesz (k i : ℕ) (h1 : goldenRatio ^ (i + 1) < k)
    (h2 : (k : ℝ) < goldenRatio ^ (i + 2)) :
    (∀ᶠ n in atTop, OnTurnR ((k : ℝ) * Nat.fib n) (n + i + 1)) ∧
    Tendsto (fun n => thetaR ((k : ℝ) * Nat.fib n) (n + i + 1)) atTop
      (𝓝 (360 * ((k : ℝ) - goldenRatio ^ (i + 1)) / goldenRatio ^ i)) := by
  have := szorzo_sugar_valos (k : ℝ) i 0 (by simpa using h1) (by simpa using h2)
  simpa using this

/-! ## 4. A cikk alakja: tetszőleges egész j (0 és negatív is) -/

/-- **12. tétel, a cikk alakjában.** Ha k valós, j egész és φʲ < k < φʲ⁺¹, akkor vannak
    olyan a, b természetes számok, hogy a + 1 − b = j, elég nagy n-re k·F(n+b) az
    (n+a+1)-edik fordulaton áll (vagyis k·F(N) az (N+j)-edik fordulaton, N = n + b), és
    a szöge 360°·(k − φʲ)/φʲ⁻¹-hez tart. -/
theorem szorzo_sugar_j (k : ℝ) (j : ℤ)
    (h1 : goldenRatio ^ j < k) (h2 : k < goldenRatio ^ (j + 1)) :
    ∃ a b : ℕ, (a : ℤ) + 1 - b = j ∧
      (∀ᶠ n in atTop, OnTurnR (k * Nat.fib (n + b)) (n + a + 1)) ∧
      Tendsto (fun n => thetaR (k * Nat.fib (n + b)) (n + a + 1)) atTop
        (𝓝 (360 * (k - goldenRatio ^ j) / goldenRatio ^ (j - 1))) := by
  have hφ0 : goldenRatio ≠ 0 := goldenRatio_ne_zero
  set b : ℕ := (1 - j).toNat with hb
  set a : ℕ := (j - 1 + b).toNat with ha
  have hab : (a : ℤ) = j - 1 + b := by omega
  have E1 : goldenRatio ^ (a + 1) = goldenRatio ^ j * goldenRatio ^ b := by
    rw [← zpow_natCast, ← zpow_natCast goldenRatio b, ← zpow_add₀ hφ0]
    congr 1
    push_cast
    omega
  have E2 : goldenRatio ^ (a + 2) = goldenRatio ^ (j + 1) * goldenRatio ^ b := by
    rw [← zpow_natCast, ← zpow_natCast goldenRatio b, ← zpow_add₀ hφ0]
    congr 1
    push_cast
    omega
  have E3 : goldenRatio ^ a = goldenRatio ^ (j - 1) * goldenRatio ^ b := by
    rw [← zpow_natCast, ← zpow_natCast goldenRatio b, ← zpow_add₀ hφ0]
    congr 1
  have hpos : 0 < goldenRatio ^ b := pow_pos goldenRatio_pos b
  have h1' : goldenRatio ^ (a + 1) < k * goldenRatio ^ b := by
    rw [E1]; exact mul_lt_mul_of_pos_right h1 hpos
  have h2' : k * goldenRatio ^ b < goldenRatio ^ (a + 2) := by
    rw [E2]; exact mul_lt_mul_of_pos_right h2 hpos
  obtain ⟨m1, m2⟩ := szorzo_sugar_valos k a b h1' h2'
  refine ⟨a, b, by omega, m1, ?_⟩
  have hj : goldenRatio ^ (j - 1) ≠ 0 := zpow_ne_zero _ hφ0
  convert m2 using 2
  rw [E1, E3]
  field_simp

end SzorzoValos

#print axioms SzorzoValos.szorzo_sugar_valos
#print axioms SzorzoValos.szorzo_sugar_egesz
#print axioms SzorzoValos.szorzo_sugar_j
