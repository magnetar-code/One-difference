/-
  Prímmentes és prímet hordozó sugarak minden nyílt szögszektorban: a prímcikk 3. tétele.
  Opus (Opus_R36), 2027-01-01/02. Cikk: Molnár G., 10.5281/zenodo.25871835, 3. tétel (kézi bizonyítás: Dotti).
  A gépi út két egyszerűsítése:
   * a prímszámtételből csak annyi kell, hogy (x, (1+ε)x]-ben nagy x-re van prím (Mathlib);
   * a „végtelen sok” abból jön, hogy minden részszektorban is van ilyen sor.

  FŐ KIMONDÁS: tetel_3. Definíciók: wsor r n = W(r, n+1); szog v a diagram szöge fokban;
  HatarIrany r ϑ: a sor tagjainak szöge ϑ-hoz tart; Primitiv r: az első két tag relatív prím.
-/
import Mathlib
import Spek.WythoffSuruseg

open Finset Filter Topology Real
open scoped goldenRatio

namespace WythoffSzektor
open WythoffSuruseg

/-- az r-edik Wythoff-sor n-edik tagja, n = 0, 1, 2, …: W(r, n+1) = F(n+2)·⌊rφ⌋ + (r−1)·F(n+1) -/
noncomputable def wsor (r n : ℕ) : ℕ := sor (⌊(r:ℝ) * φ⌋₊ + r - 1) (2 * ⌊(r:ℝ) * φ⌋₊ + r - 1) n

/-- a v szám szöge fokban: ha F(m) ≤ v < F(m+1), akkor 360·(v − F(m))/F(m−1) -/
noncomputable def szog (v : ℕ) : ℝ :=
  360 * (((v:ℝ) - Nat.fib (Nat.greatestFib v)) / Nat.fib (Nat.greatestFib v - 1))

/-- a sor határiránya ϑ fok -/
def HatarIrany (r : ℕ) (ϑ : ℝ) : Prop := Tendsto (fun n => szog (wsor r n)) atTop (𝓝 ϑ)

/-- primitív sor: az első két tagnak nincs közös osztója -/
def Primitiv (r : ℕ) : Prop := Nat.gcd (wsor r 0) (wsor r 1) = 1

/-- az értelmezés egyezik a Wythoff-tömb képletével -/
theorem wsor_keplet (r n : ℕ) (hr : 1 ≤ r) :
    wsor r n = Nat.fib (n+2) * ⌊(r:ℝ) * φ⌋₊ + (r - 1) * Nat.fib (n+1) := by
  have h : ∀ n, wsor r n = Nat.fib (n+2) * ⌊(r:ℝ) * φ⌋₊ + (r - 1) * Nat.fib (n+1) ∧
      wsor r (n+1) = Nat.fib (n+3) * ⌊(r:ℝ) * φ⌋₊ + (r - 1) * Nat.fib (n+2) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp only [wsor, sor_zero]; norm_num; omega
      · simp only [wsor, zero_add, sor_one]; norm_num [Nat.fib_add_two]; omega
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have : wsor r (n+1+1) = wsor r n + wsor r (n+1) := sor_add_two _ _ _
      rw [this, ih.1, ih.2, show n + 1 + 3 = (n+2) + 2 by ring, Nat.fib_add_two (n := n+2),
        show n + 1 + 2 = (n+1) + 2 by ring, Nat.fib_add_two (n := n+1)]
      ring
  exact (h n).1

lemma wsor0 (x : ℕ) : wsor (x+1) 0 = x + yy x := by
  simp only [wsor, sor_zero, ← t_eq, yy_t]; omega
lemma wsor1 (x : ℕ) : wsor (x+1) 1 = x + 2 * yy x := by
  simp only [wsor, sor_one, ← t_eq, yy_t]; omega
lemma wsor_rec (r n : ℕ) : wsor r (n+2) = wsor r n + wsor r (n+1) := sor_add_two _ _ _

/-! ## 1. Binet-alak -/

/-- K és a konjugáltja, x = r − 1-gyel -/
noncomputable def KK (x : ℕ) : ℝ := (x + 2 * yy x) + (φ - 1) * (x + yy x)
noncomputable def Kc (x : ℕ) : ℝ := (x + 2 * yy x) - φ * (x + yy x)

lemma yy_szig (x : ℕ) : (yy x : ℝ) < ((x:ℝ) + 1) * φ := by
  refine lt_of_le_of_ne (yy_also x) fun h => ?_
  have hx : ((x:ℝ) + 1) ≠ 0 := by positivity
  exact goldenRatio_irrational ⟨(yy x : ℚ) / (x + 1), by
    push_cast; rw [div_eq_iff hx, h]; ring⟩

lemma Kc_hatar (x : ℕ) : 0 < Kc x ∧ Kc x < φ - 1 := by
  have h1 := yy_szig x; have h2 := yy_felso x
  have h3 := goldenRatio_sq; have h4 := one_lt_goldenRatio; have h5 := goldenRatio_lt_two
  have h : Kc x = (2 - φ) * (yy x - φ * x) := by unfold Kc; linear_combination (-(x:ℝ)) * h3
  rw [h]
  constructor
  · apply mul_pos (by linarith); linarith
  · have : (2 - φ) * (yy x - φ * x) < (2 - φ) * φ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    nlinarith

/-- u(n)·√5 = K·φⁿ − K*·ψⁿ és u(n+1) − φ·u(n) = K*·ψⁿ -/
lemma binet (x n : ℕ) : (wsor (x+1) n : ℝ) * √5 = KK x * φ^n - Kc x * ψ^n := by
  have h5 : √5 = 2 * φ - 1 := by unfold goldenRatio; ring
  have h3 := goldenRatio_sq
  have hp : ψ = 1 - φ := by rw [← goldenRatio_add_goldenConj]; ring
  have h : ∀ n, (wsor (x+1) n : ℝ) * √5 = KK x * φ^n - Kc x * ψ^n ∧
      (wsor (x+1) (n+1) : ℝ) * √5 = KK x * φ^(n+1) - Kc x * ψ^(n+1) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, wsor0, wsor1, h5, hp]
      unfold KK Kc
      push_cast
      constructor
      · ring
      · linear_combination (-(2 * (x:ℝ) + 2 * yy x) + 0) * h3 + ((2:ℝ) * x + 2 * yy x) * h3
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h6 : φ^(n+2) = φ^n + φ^(n+1) := by rw [pow_add, h3]; ring
      have h7 : ψ^(n+2) = ψ^n + ψ^(n+1) := by rw [pow_add, goldenConj_sq]; ring
      rw [show n + 1 + 1 = n + 2 by ring, wsor_rec]
      push_cast
      rw [add_mul, ih.1, ih.2, h6, h7]; ring
  exact (h n).1

lemma kovetkezo (x n : ℕ) : (wsor (x+1) (n+1) : ℝ) - φ * wsor (x+1) n = Kc x * ψ^n := by
  have hp : ψ = 1 - φ := by rw [← goldenRatio_add_goldenConj]; ring
  induction n with
  | zero => rw [zero_add, wsor0, wsor1]; unfold Kc; push_cast; ring
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, wsor_rec, pow_succ, ← mul_assoc, ← ih, hp]
    push_cast
    linear_combination (-(wsor (x+1) n : ℝ)) * goldenRatio_sq

lemma psi_abs : |ψ| = φ - 1 := by
  rw [abs_of_neg goldenConj_neg, ← one_sub_goldenConj]; ring

lemma psi_pow_le (n : ℕ) : |ψ^n| ≤ 1 := by
  rw [abs_pow, psi_abs]
  exact pow_le_one₀ (by linarith [one_lt_goldenRatio]) (by linarith [goldenRatio_lt_two])

lemma Kc_psi (x n : ℕ) : |Kc x * ψ^n| ≤ 1 := by
  obtain ⟨a, b⟩ := Kc_hatar x
  rw [abs_mul, abs_of_pos a]
  have := psi_pow_le n
  have := goldenRatio_lt_two
  have h := abs_nonneg (ψ^n)
  nlinarith

/-! ## 2. A határirány -/

lemma psi_lim : Tendsto (fun i : ℕ => 1 / φ^i) atTop (𝓝 0) := by
  have : Tendsto (fun i : ℕ => (1/φ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity [goldenRatio_pos])
      ((div_lt_one goldenRatio_pos).mpr one_lt_goldenRatio)
  exact this.congr fun i => by rw [div_pow, one_pow]

lemma phi_pow_tendsto : Tendsto (fun j : ℕ => φ^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio

/-- ha |z i| ≤ 1, akkor z i / φ^(m+i) → 0 -/
lemma kicsi_lim (m : ℕ) (z : ℕ → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    Tendsto (fun i => z i / φ^(m+i)) atTop (𝓝 0) := by
  have h := psi_lim.comp (tendsto_add_atTop_nat m)
  refine squeeze_zero_norm (fun i => ?_) h
  have hp : (0:ℝ) < φ^(m+i) := pow_pos goldenRatio_pos _
  simp only [Function.comp, Real.norm_eq_abs, abs_div, abs_of_pos hp]
  rw [add_comm i m]
  exact div_le_div_of_nonneg_right (hz i) hp.le

lemma fib_lim (m : ℕ) : Tendsto (fun i : ℕ => (Nat.fib (m+i) : ℝ) * √5 / φ^(m+i)) atTop (𝓝 1) := by
  have h := (kicsi_lim m (fun i => ψ^(m+i)) (fun i => psi_pow_le _)).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  have hp : φ^(m+i) ≠ 0 := (pow_pos goldenRatio_pos _).ne'
  have h5 : √5 ≠ 0 := by positivity
  rw [Real.coe_fib_eq, div_mul_cancel₀ _ h5, sub_div, div_self hp]

lemma fib_lim' (m : ℕ) : Tendsto (fun i : ℕ => (Nat.fib (m+i+1) : ℝ) * √5 / φ^(m+i)) atTop (𝓝 φ) := by
  have h := ((fib_lim (m+1)).mul_const φ)
  rw [one_mul] at h
  refine h.congr fun i => ?_
  have hp : φ^(m+i) ≠ 0 := (pow_pos goldenRatio_pos _).ne'
  have h0 := goldenRatio_ne_zero
  rw [show m + 1 + i = m + i + 1 by ring, pow_succ]
  field_simp

/-- ha K·φ^n₀ = κ·φ^m₀ és 1 < κ < φ, akkor a sor határiránya 360°·φ(κ − 1) -/
theorem hatarirany (x n₀ m₀ : ℕ) (κ : ℝ) (h : KK x * φ^n₀ = κ * φ^m₀) (h1 : 1 < κ) (h2 : κ < φ) :
    HatarIrany (x+1) (360 * (φ * (κ - 1))) := by
  have h5 : (0:ℝ) < √5 := by positivity
  have hU : Tendsto (fun i : ℕ => (wsor (x+1) (n₀+i) : ℝ) * √5 / φ^(m₀+i)) atTop (𝓝 κ) := by
    have h3 := (kicsi_lim m₀ (fun i => Kc x * ψ^(n₀+i)) (fun i => Kc_psi x _)).const_sub κ
    rw [sub_zero] at h3
    refine h3.congr fun i => ?_
    have hp : φ^(m₀+i) ≠ 0 := (pow_pos goldenRatio_pos _).ne'
    rw [binet, pow_add φ n₀ i, ← mul_assoc, h, mul_assoc, ← pow_add, sub_div, mul_div_cancel_right₀ _ hp]
  have hG := fib_lim m₀
  have hH := fib_lim' m₀
  have hlim : Tendsto (fun i : ℕ => 360 * (((wsor (x+1) (n₀+i) : ℝ) * √5 / φ^(m₀+i)
      - (Nat.fib (m₀+i) : ℝ) * √5 / φ^(m₀+i)) /
      ((Nat.fib (m₀+i+1) : ℝ) * √5 / φ^(m₀+i) - (Nat.fib (m₀+i) : ℝ) * √5 / φ^(m₀+i)))) atTop
      (𝓝 (360 * ((κ - 1) / (φ - 1)))) :=
    ((hU.sub hG).div (hH.sub hG) (by linarith [one_lt_goldenRatio])).const_mul 360
  have hval : (κ - 1) / (φ - 1) = φ * (κ - 1) := by
    have h3 := goldenRatio_sq
    rw [div_eq_iff (by linarith [one_lt_goldenRatio])]
    linear_combination (-(κ - 1)) * h3
  rw [hval] at hlim
  unfold HatarIrany
  rw [← tendsto_add_atTop_iff_nat n₀]
  refine hlim.congr' ?_
  filter_upwards [hG.eventually_lt hU h1, hU.eventually_lt hH h2, eventually_gt_atTop 0] with i e1 e2 hi
  have hp : (0:ℝ) < φ^(m₀+i) := pow_pos goldenRatio_pos _
  rw [div_lt_div_iff_of_pos_right hp, mul_lt_mul_iff_left₀ h5] at e1 e2
  have f1 : Nat.fib (m₀+i) < wsor (x+1) (n₀+i) := by exact_mod_cast e1
  have f2 : wsor (x+1) (n₀+i) < Nat.fib (m₀+i+1) := by exact_mod_cast e2
  have hm : Nat.greatestFib (wsor (x+1) (n₀+i)) = m₀+i :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.greatestFib_lt.mpr f2)) (Nat.le_greatestFib.mpr f1.le)
  have hf : (Nat.fib (m₀+i+1) : ℝ) - Nat.fib (m₀+i) = Nat.fib (m₀+i-1) := by
    obtain ⟨k, hk⟩ : ∃ k, m₀ + i = k + 1 := ⟨m₀+i-1, by omega⟩
    rw [hk, Nat.fib_add_two, Nat.add_sub_cancel]; push_cast; ring
  rw [add_comm i n₀, szog, hm, ← hf, ← sub_div, ← sub_div, ← sub_mul, ← sub_mul,
    div_div_div_cancel_right₀ hp.ne', mul_div_mul_right _ _ h5.ne']

/-! ## 3. Minden pozitív egész rajta van egy soron -/

lemma lepes (x n w : ℕ) (hw : wsor (x+1) n = w) : wsor (x+1) (n+1) + 1 = yy w := by
  have h := kovetkezo x n
  rw [hw] at h
  obtain ⟨k0, k1⟩ := Kc_hatar x
  have g1 := one_lt_goldenRatio; have g2 := goldenRatio_lt_two; have g3 := goldenRatio_sq
  have hb : -(2 - φ) < Kc x * ψ^n ∧ Kc x * ψ^n ≤ φ - 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, mul_one]; constructor <;> linarith
    · have h1 : |ψ^n| ≤ φ - 1 := by
        rw [abs_pow, psi_abs]
        exact pow_le_of_le_one (by linarith) (by linarith) hn.ne'
      have h2 : |Kc x * ψ^n| < (φ - 1) * (φ - 1) := by
        rw [abs_mul, abs_of_pos k0]
        have := abs_nonneg (ψ^n)
        nlinarith
      have h3 : (φ - 1) * (φ - 1) = 2 - φ := by linear_combination g3
      rw [h3] at h2
      obtain ⟨a, b⟩ := abs_lt.mp h2
      exact ⟨a, by nlinarith⟩
  symm
  rw [yy, Nat.floor_eq_iff (by positivity [goldenRatio_pos])]
  push_cast
  constructor <;> linarith [hb.1, hb.2]

theorem fedes (v : ℕ) (hv : 1 ≤ v) : ∃ x n, wsor (x+1) n = v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    have g1 := one_lt_goldenRatio; have g2 := goldenRatio_lt_two; have g3 := goldenRatio_sq
    have g4 := le_phi
    have hvR : (1:ℝ) ≤ v := by exact_mod_cast hv
    set s := ⌈((v:ℝ)+1)/φ⌉₊ with hs
    have s1 : ((v:ℝ)+1)/φ ≤ s := Nat.le_ceil _
    have s2 : (s:ℝ) < ((v:ℝ)+1)/φ + 1 := Nat.ceil_lt_add_one (by positivity [goldenRatio_pos])
    rw [div_le_iff₀ goldenRatio_pos] at s1
    have s2' : ((s:ℝ) - 1) * φ < v + 1 := by
      rw [← lt_div_iff₀ goldenRatio_pos]; linarith
    have hs2 : 2 ≤ s := by
      by_contra hc
      have : (s:ℝ) ≤ 1 := by exact_mod_cast (by omega : s ≤ 1)
      nlinarith
    have hs2R : (2:ℝ) ≤ s := by exact_mod_cast hs2
    by_cases hc : (s:ℝ) * φ < v + 2
    · -- v + 1 = ⌊sφ⌋: v a w = s − 1 rákövetkezője
      obtain ⟨w, hw⟩ : ∃ w, s = w + 1 := ⟨s - 1, by omega⟩
      have hwR : (s:ℝ) = w + 1 := by exact_mod_cast hw
      have hwv : w < v := by
        have : (w:ℝ) < v := by nlinarith
        exact_mod_cast this
      obtain ⟨x, n, hn⟩ := ih w hwv (by omega)
      refine ⟨x, n+1, ?_⟩
      have h1 := lepes x n w hn
      have h2 : yy w = v + 1 := by
        rw [yy, Nat.floor_eq_iff (by positivity [goldenRatio_pos]), ← hwR]
        push_cast
        constructor <;> linarith
      omega
    · -- v a q = v + 2 − s indexű sor első tagja
      push Not at hc
      have hsv : s ≤ v + 1 := by
        have : (s:ℝ) < v + 2 := by nlinarith
        have : s < v + 2 := by exact_mod_cast this
        omega
      have hc' : (v:ℝ) + 2 < s * φ := by
        refine lt_of_le_of_ne hc fun h => ?_
        have hs0 : (s:ℝ) ≠ 0 := by linarith
        exact goldenRatio_irrational ⟨((v:ℚ)+2)/s, by push_cast; rw [div_eq_iff hs0, h]; ring⟩
      refine ⟨v + 1 - s, 0, ?_⟩
      rw [wsor0]
      have hcast : ((v + 1 - s : ℕ):ℝ) = v + 1 - s := by rw [Nat.cast_sub hsv]; push_cast; ring
      have h2 : yy (v + 1 - s) = s - 1 := by
        rw [yy, Nat.floor_eq_iff (by positivity [goldenRatio_pos]), hcast, Nat.cast_sub (by omega)]
        push_cast
        constructor <;> nlinarith
      rw [h2]; omega

/-! ## 4. Prímet hordozó sor primitív -/

lemma wsor_mono (x n : ℕ) : wsor (x+1) 0 ≤ wsor (x+1) n := by
  have h : ∀ n, wsor (x+1) 0 ≤ wsor (x+1) n ∧ wsor (x+1) 0 ≤ wsor (x+1) (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, by rw [zero_add, wsor0, wsor1]; omega⟩
    | succ n ih => exact ⟨ih.2, by rw [show n+1+1 = n+2 by ring, wsor_rec]; omega⟩
  exact (h n).1

lemma wsor_dvd (r g : ℕ) (h0 : g ∣ wsor r 0) (h1 : g ∣ wsor r 1) (n : ℕ) : g ∣ wsor r n := by
  have h : ∀ n, g ∣ wsor r n ∧ g ∣ wsor r (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [show n+1+1 = n+2 by ring, wsor_rec]; exact dvd_add ih.1 ih.2⟩
  exact (h n).1

theorem primes_sor_primitiv (r : ℕ) (hr : 1 ≤ r) (h : ∃ k, (wsor r k).Prime) : Primitiv r := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 1 := ⟨r - 1, by omega⟩
  obtain ⟨k, hk⟩ := h
  unfold Primitiv
  by_contra hg
  have g0 := Nat.gcd_dvd_left (wsor (x+1) 0) (wsor (x+1) 1)
  have g1 := Nat.gcd_dvd_right (wsor (x+1) 0) (wsor (x+1) 1)
  have hgk := wsor_dvd _ _ g0 g1 k
  have hgp := (hk.eq_one_or_self_of_dvd _ hgk).resolve_left hg
  rw [hgp] at g0 g1
  have hy := yy_pos x
  have hle := Nat.le_of_dvd (by rw [wsor0]; omega) g0
  have hmono := wsor_mono x k
  have heq : wsor (x+1) k = x + yy x := by rw [← wsor0]; omega
  rw [heq, wsor1, show x + 2 * yy x = (x + yy x) + yy x by ring] at g1
  have g2 := Nat.le_of_dvd hy ((Nat.dvd_add_right dvd_rfl).mp g1)
  have hx0 : x = 0 := by omega
  subst hx0
  have h1 : yy 0 = 1 := by
    have := yy_kicsi 0; omega
  rw [h1] at heq
  rw [heq] at hk
  exact Nat.not_prime_one (by simpa using hk)

lemma primitiv_of_gcd (x : ℕ) (h : Nat.gcd x (yy x) = 1) : Primitiv (x+1) := by
  unfold Primitiv
  rw [wsor0, wsor1, show x + 2 * yy x = yy x + (x + yy x) by ring, Nat.gcd_add_self_right,
    Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
  exact h

/-! ## 5. Van ilyen sor minden szektorban -/

/-- pozitív sűrűségű halmaznak minden elég nagy [A·T, B·T) szakaszban van eleme -/
lemma suru_szakasz (S : ℕ → Finset ℕ) (P : ℕ → Prop) (hS : ∀ N x, x ∈ S N ↔ x < N ∧ P x)
    (δ : ℝ) (hδ : 0 < δ) (h : Tendsto (fun N : ℕ => ((S N).card : ℝ) / N) atTop (𝓝 δ))
    (A B : ℝ) (hA : 0 < A) (hAB : A < B) :
    ∀ᶠ T : ℝ in atTop, ∃ x : ℕ, P x ∧ A * T ≤ x ∧ (x:ℝ) < B * T := by
  have key : ∀ C : ℝ, 0 < C → Tendsto (fun T : ℝ => ((S ⌈C * T⌉₊).card : ℝ) / T) atTop (𝓝 (δ * C)) := by
    intro C hC
    have h1 : Tendsto (fun T : ℝ => ⌈C * T⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hC)
    have h2 := (h.comp h1).mul (tendsto_nat_ceil_mul_div_atTop hC.le)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : ((⌈C * T⌉₊ : ℕ) : ℝ) ≠ 0 := by
      have := Nat.ceil_pos.mpr (mul_pos hC hT); positivity
    simp only [Function.comp]
    field_simp
  filter_upwards [(key A hA).eventually_lt (key B (hA.trans hAB)) (by nlinarith), eventually_gt_atTop 0]
    with T h1 hT
  rw [div_lt_div_iff_of_pos_right hT] at h1
  have h2 : (S ⌈A * T⌉₊).card < (S ⌈B * T⌉₊).card := by exact_mod_cast h1
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  rw [hS] at hx hx'
  refine ⟨x, hx.2, ?_, Nat.lt_ceil.mp hx.1⟩
  by_contra hc
  push Not at hc
  exact hx' ⟨Nat.lt_ceil.mpr hc, hx.2⟩

lemma KK_becsles (x : ℕ) : |KK x - (3 * φ + 1) * x| ≤ 10 := by
  have h1 := yy_also x; have h2 := yy_felso x
  have h3 := goldenRatio_sq; have h4 := one_lt_goldenRatio; have h5 := goldenRatio_lt_two
  have h : KK x - (3 * φ + 1) * x = (φ + 1) * (yy x - φ * x) := by
    unfold KK; linear_combination (x:ℝ) * h3
  rw [h, abs_mul, abs_of_pos (by linarith)]
  have : |(yy x:ℝ) - φ * x| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg ((yy x:ℝ) - φ * x)]

/-- a κ-ablakból a szektor -/
lemma szektorba (x n₀ m₀ : ℕ) (κ α β : ℝ) (h : KK x * φ^n₀ = κ * φ^m₀) (hα : 0 ≤ α) (hβ : β ≤ 360)
    (h1 : 1 + α/360 * (φ - 1) < κ) (h2 : κ < 1 + β/360 * (φ - 1)) :
    ∃ ϑ ∈ Set.Ioo α β, HatarIrany (x+1) ϑ := by
  have g1 := one_lt_goldenRatio
  have g3 := goldenRatio_sq
  have k1 : 1 < κ := by
    have : 0 ≤ α/360 * (φ - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have k2 : κ < φ := by
    have : β/360 * (φ - 1) ≤ 1 * (φ - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine ⟨_, ⟨?_, ?_⟩, hatarirany x n₀ m₀ κ h k1 k2⟩
  · have : φ * (α/360 * (φ - 1)) < φ * (κ - 1) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have e : φ * (α/360 * (φ - 1)) = α/360 := by linear_combination (α/360) * g3
    linarith
  · have : φ * (κ - 1) < φ * (β/360 * (φ - 1)) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have e : φ * (β/360 * (φ - 1)) = β/360 := by linear_combination (β/360) * g3
    linarith

theorem van_primmentes (α β : ℝ) (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 360) :
    ∃ r, 1 ≤ r ∧ Primitiv r ∧ (∀ k, ¬ (wsor r k).Prime) ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ := by
  have g1 := one_lt_goldenRatio
  set A := 1 + α/360 * (φ - 1) with hA
  set B := 1 + β/360 * (φ - 1) with hB
  have hA1 : 1 ≤ A := by
    have : 0 ≤ α/360 * (φ - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hAB : A < B := by
    have : α/360 * (φ - 1) < β/360 * (φ - 1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  set c := 3 * φ + 1 with hc
  have hc0 : 0 < c := by linarith
  set P : ℕ → Prop := fun x => (x ≡ r0 - 1 [MOD M] ∧ yy x ≡ t0 [MOD M]) ∧ Nat.gcd x (yy x) = 1
  have hdens := primitiv_suruseg M (r0 - 1) t0 M_pos M_cop
  rw [← deltaM_eq] at hdens
  have h1 := suru_szakasz (primitivOsztaly M (r0 - 1) t0) P
    (fun N x => by simp only [primitivOsztaly, osztaly, Finset.mem_filter, Finset.mem_range, P]; tauto)
    deltaM deltaM_pos hdens ((2*A+B)/3/c) ((A+2*B)/3/c) (div_pos (by linarith) hc0)
    (by rw [div_lt_div_iff_of_pos_right hc0]; linarith)
  have h2 := phi_pow_tendsto.eventually
    ((h1.and (eventually_gt_atTop (30/(B-A)))).and (eventually_gt_atTop (2521 * c)))
  obtain ⟨j, ⟨⟨x, hP, x1, x2⟩, hT⟩, hT2⟩ := h2.exists
  set T := φ^j with hTdef
  have hT0 : 0 < T := pow_pos goldenRatio_pos _
  rw [div_lt_iff₀ (by linarith)] at hT
  have y1 : (2*A+B)/3 * T ≤ c * x := by
    have : (2*A+B)/3/c * T = (2*A+B)/3 * T / c := by ring
    rw [this, div_le_iff₀ hc0] at x1; linarith
  have y2 : c * x < (A+2*B)/3 * T := by
    have : (A+2*B)/3/c * T = (A+2*B)/3 * T / c := by ring
    rw [this, lt_div_iff₀ hc0] at x2; linarith
  obtain ⟨k1, k2⟩ := abs_le.mp (KK_becsles x)
  rw [← hc] at k1 k2
  have hx : 2521 < x := by
    have : (2521:ℝ) < x := by
      have h3 : 2521 * c < c * x := by nlinarith
      nlinarith
    exact_mod_cast this
  refine ⟨x+1, by omega, primitiv_of_gcd x hP.2, ?_, ?_⟩
  · intro k
    have h3 := wythoff_primmentes (x+1)
      ((modEq_pred x r0 (by norm_num [r0])).mpr hP.1.1) (by rw [← yy_t]; exact hP.1.2) (by omega) k
    rwa [t_eq] at h3
  · refine szektorba x 0 j (KK x / T) α β ?_ hα hβ ?_ ?_
    · rw [pow_zero, mul_one, div_mul_cancel₀ _ hT0.ne']
    · rw [← hA, lt_div_iff₀ hT0]; nlinarith
    · rw [← hB, div_lt_iff₀ hT0]; nlinarith

theorem van_primes (α β : ℝ) (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 360) :
    ∃ r, 1 ≤ r ∧ (∃ k, (wsor r k).Prime) ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ := by
  have g1 := one_lt_goldenRatio
  have h5 : (0:ℝ) < √5 := by positivity
  set A := 1 + α/360 * (φ - 1) with hA
  set B := 1 + β/360 * (φ - 1) with hB
  have hA1 : 1 ≤ A := by
    have : 0 ≤ α/360 * (φ - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hAB : A < B := by
    have : α/360 * (φ - 1) < β/360 * (φ - 1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  set A1 := (2*A+B)/3 with hA1def
  set B1 := (A+2*B)/3 with hB1def
  have hA10 : 0 < A1 := by rw [hA1def]; linarith
  have hε : 0 < B1/A1 - 1 := by rw [sub_pos, lt_div_iff₀ hA10]; linarith
  have hlim : Tendsto (fun m : ℕ => A1 / √5 * φ^m) atTop atTop :=
    phi_pow_tendsto.const_mul_atTop (by positivity)
  obtain ⟨m, ⟨p, hp, p1, p2⟩, hT⟩ := ((hlim.eventually (Nat.eventually_exists_prime_mem_Ioc hε)).and
    (phi_pow_tendsto.eventually (eventually_gt_atTop (3/(B-A))))).exists
  set T := φ^m with hTdef
  have hT0 : 0 < T := pow_pos goldenRatio_pos _
  rw [div_lt_iff₀ (by linarith)] at hT
  have q1 : A1 * T < p * √5 := by
    have : A1 / √5 * T = A1 * T / √5 := by ring
    rwa [this, div_lt_iff₀ h5] at p1
  have q2 : p * √5 ≤ B1 * T := by
    have : (1 + (B1/A1 - 1)) * (A1 / √5 * T) = B1 * T / √5 := by field_simp; ring
    rwa [this, le_div_iff₀ h5] at p2
  obtain ⟨x, n, hn⟩ := fedes p hp.one_lt.le
  have hb := binet x n
  rw [hn] at hb
  obtain ⟨e1, e2⟩ := abs_le.mp (Kc_psi x n)
  refine ⟨x+1, by omega, ⟨n, by rw [hn]; exact hp⟩, ?_⟩
  refine szektorba x n m (KK x * φ^n / T) α β ?_ hα hβ ?_ ?_
  · rw [div_mul_cancel₀ _ hT0.ne']
  · rw [← hA, lt_div_iff₀ hT0]; nlinarith
  · rw [← hB, div_lt_iff₀ hT0]; nlinarith

/-! ## 6. Végtelen sok -/

/-- ha minden szektorban van egy P tulajdonságú sor, akkor minden szektorban végtelen sok van -/
lemma vegtelen (P : ℕ → Prop)
    (h : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 360 → ∃ r, P r ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 360) :
    {r | P r ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ}.Infinite := by
  intro hfin
  set D : Set ℝ := {ϑ | ∃ r ∈ {r | P r ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ}, HatarIrany r ϑ} with hD
  have hDfin : D.Finite := by
    have : D = ⋃ r ∈ {r | P r ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ}, {ϑ | HatarIrany r ϑ} := by
      ext ϑ; simp [hD]
    rw [this]
    refine hfin.biUnion fun r _ => Set.Subsingleton.finite ?_
    intro a ha b hb
    exact tendsto_nhds_unique ha hb
  have hopen : IsOpen (Set.Ioo α β \ D) := isOpen_Ioo.sdiff hDfin.isClosed
  obtain ⟨y, hy⟩ : (Set.Ioo α β \ D).Nonempty := ((Set.Ioo_infinite hαβ).sdiff hDfin).nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hy
  rw [Real.ball_eq_Ioo] at hball
  have hmid : ∀ z ∈ Set.Ioo (y - ε/2) (y + ε/2), z ∈ Set.Ioo α β \ D := fun z hz =>
    hball ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have b1 : α ≤ y - ε/2 := by
    have := (@hball (y - ε/2) ⟨by linarith, by linarith⟩).1.1; linarith
  have b2 : y + ε/2 ≤ β := by
    have := (@hball (y + ε/2) ⟨by linarith, by linarith⟩).1.2; linarith
  obtain ⟨r, hr, ϑ, hϑ, hir⟩ := h (y - ε/2) (y + ε/2) (by linarith) (by linarith) (by linarith)
  have h1 := hmid ϑ hϑ
  exact h1.2 ⟨r, ⟨hr, ϑ, h1.1, hir⟩, hir⟩

/-- **3. TÉTEL.** A Molnár-diagram minden nyílt (α, β) szögszektorára (0° ≤ α < β ≤ 360°):
(1) végtelen sok primitív, teljesen prímmentes Wythoff-sor határiránya esik a szektorba;
(2) végtelen sok legalább egy prímet hordozó Wythoff-sor határiránya esik a szektorba;
(3) minden prímet hordozó sor primitív. -/
theorem tetel_3 (α β : ℝ) (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 360) :
    {r | (1 ≤ r ∧ Primitiv r ∧ ∀ k, ¬ (wsor r k).Prime) ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ}.Infinite ∧
    {r | (1 ≤ r ∧ ∃ k, (wsor r k).Prime) ∧ ∃ ϑ ∈ Set.Ioo α β, HatarIrany r ϑ}.Infinite ∧
    ∀ r, 1 ≤ r → (∃ k, (wsor r k).Prime) → Primitiv r := by
  refine ⟨vegtelen _ (fun a b h1 h2 h3 => ?_) α β hα hαβ hβ,
    vegtelen _ (fun a b h1 h2 h3 => ?_) α β hα hαβ hβ, primes_sor_primitiv⟩
  · obtain ⟨r, a, b, c, d⟩ := van_primmentes a b h1 h2 h3
    exact ⟨r, ⟨a, b, c⟩, d⟩
  · obtain ⟨r, a, b, c⟩ := van_primes a b h1 h2 h3
    exact ⟨r, ⟨a, b⟩, c⟩

/-! ## 7. Az 1. tétel: a sugár azonosítja a sort -/

lemma yy_szigmono : StrictMono yy := by
  apply strictMono_nat_of_lt_succ
  intro x
  have h1 := yy_also x; have h2 := yy_felso (x+1)
  have := one_lt_goldenRatio
  push_cast at h2
  have : (yy x:ℝ) < yy (x+1) := by nlinarith
  exact_mod_cast this

/-- első tag soha nem rákövetkező: ⌊sφ⌋ ≠ ⌊tφ²⌋ -/
lemma nem_kovetkezo (x w : ℕ) : x + yy x + 1 ≠ yy w := by
  intro h
  have a1 := yy_szig x; have a2 := yy_felso x
  have b1 := yy_szig w; have b2 := yy_felso w
  have g3 := goldenRatio_sq; have g1 := one_lt_goldenRatio; have g2 := goldenRatio_lt_two
  have hR : (x:ℝ) + yy x + 1 = yy w := by exact_mod_cast h
  -- n = x + 1, k = y(x), n + k = y(w): (w+1)φ ∈ (n+k, n+k+1), nφ ∈ (k, k+1)
  -- ezért w + 1 < (n+k+1)(φ−1) < k + 1 és w + 1 > (n+k)(φ−1) > k: nincs közte egész
  have i : (φ - 1) * φ = 1 := by linear_combination g3
  have c1 : ((w:ℝ)+1) < yy x + 1 := by
    have : ((w:ℝ)+1) * ((φ-1)*φ) ≤ ((x:ℝ) + 1 + yy x + 1) * (φ - 1) := by nlinarith
    rw [i, mul_one] at this
    nlinarith
  have c2 : (yy x:ℝ) < w + 1 := by
    have : ((x:ℝ) + 1 + yy x) * (φ - 1) < ((w:ℝ)+1) * ((φ-1)*φ) := by nlinarith
    rw [i, mul_one] at this
    nlinarith
  have d1 : w + 1 < yy x + 1 := by exact_mod_cast c1
  have d2 : yy x < w + 1 := by exact_mod_cast c2
  omega

/-- a sorok diszjunktak, és egy szám egy soron egyszer fordul elő -/
theorem egyertelmu (n : ℕ) : ∀ x x' n', wsor (x+1) n = wsor (x'+1) n' → x = x' ∧ n = n' := by
  induction n with
  | zero =>
    intro x x' n' h
    cases n' with
    | zero =>
      rw [wsor0, wsor0] at h
      refine ⟨?_, rfl⟩
      rcases lt_trichotomy x x' with h1 | h1 | h1
      · have := yy_szigmono h1; omega
      · exact h1
      · have := yy_szigmono h1; omega
    | succ n' =>
      exfalso
      have h1 := lepes x' n' _ rfl
      rw [← h, wsor0] at h1
      exact nem_kovetkezo _ _ h1
  | succ n ih =>
    intro x x' n' h
    have h1 := lepes x n _ rfl
    cases n' with
    | zero =>
      exfalso
      rw [h, wsor0] at h1
      exact nem_kovetkezo _ _ h1
    | succ n' =>
      have h2 := lepes x' n' _ rfl
      rw [h, h2] at h1
      obtain ⟨a, b⟩ := ih x x' n' (yy_szigmono.injective h1).symm
      exact ⟨a, by rw [b]⟩

/-- ℤ[φ]-beli szorzás φᵐ-nel, a konjugálttal együtt -/
lemma konj (A B : ℤ) (m : ℕ) : ∃ A' B' : ℤ, ((A:ℝ) + B * φ) * φ^m = A' + B' * φ ∧
    ((A:ℝ) + B * ψ) * ψ^m = A' + B' * ψ := by
  induction m with
  | zero => exact ⟨A, B, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨A', B', h1, h2⟩ := ih
    refine ⟨B', A' + B', ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, h1]; push_cast; linear_combination (B':ℝ) * goldenRatio_sq
    · rw [pow_succ, ← mul_assoc, h2]; push_cast; linear_combination (B':ℝ) * goldenConj_sq

lemma fuggetlen (A B C D : ℤ) (h : (A:ℝ) + B * φ = C + D * φ) : A = C ∧ B = D := by
  have hBD : B = D := by
    by_contra hne
    have h1 : ((B:ℝ) - D) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact goldenRatio_irrational ⟨((C:ℚ) - A) / (B - D), by
      push_cast; rw [div_eq_iff h1]; linarith⟩
  subst hBD
  exact ⟨by have : (A:ℝ) = C := by linarith
            exact_mod_cast this, rfl⟩

/-- ha két sor K-ja csak φ-hatványban különbözik, a két sor ugyanaz -/
lemma azonos_sor (x x' m m' : ℕ) (h : KK x * φ^m' = KK x' * φ^m) : x = x' := by
  have hp : ψ = 1 - φ := by rw [← goldenRatio_add_goldenConj]; ring
  have e1 : ∀ z, KK z = ((yy z : ℤ):ℝ) + ((z + yy z : ℤ):ℝ) * φ := fun z => by
    unfold KK; push_cast; ring
  have e2 : ∀ z, Kc z = ((yy z : ℤ):ℝ) + ((z + yy z : ℤ):ℝ) * ψ := fun z => by
    rw [hp]; unfold Kc; push_cast; ring
  obtain ⟨A, B, a1, a2⟩ := konj (yy x) (x + yy x) m'
  obtain ⟨C, D, b1, b2⟩ := konj (yy x') (x' + yy x') m
  rw [e1, e1, a1, b1] at h
  obtain ⟨rfl, rfl⟩ := fuggetlen A B C D h
  have h2 : Kc x * ψ^m' = Kc x' * ψ^m := by rw [e2, e2, a2, b2]
  have h3 : KK x * φ^m' = KK x' * φ^m := by rw [e1, e1, a1, b1]
  have h4 : (wsor (x+1) m' : ℝ) = wsor (x'+1) m := by
    have h5 : √5 ≠ 0 := by positivity
    apply mul_right_cancel₀ h5
    rw [binet, binet, h2, h3]
  exact (egyertelmu m' x x' m (by exact_mod_cast h4)).1

lemma yy_nulla : yy 0 = 1 := by
  have := yy_kicsi 0; have := yy_pos 0; omega

lemma elso_sor (n : ℕ) : wsor (0+1) n = Nat.fib (n+2) := by
  rw [wsor_keplet _ _ (by norm_num), ← t_eq, ← yy_t, yy_nulla]; simp

lemma elso_irany : HatarIrany (0+1) 0 := by
  unfold HatarIrany
  refine tendsto_const_nhds.congr fun n => ?_
  rw [elso_sor, szog, Nat.greatestFib_fib (by omega)]; simp

/-- minden sorhoz: K = κ·φᵐ, 1 ≤ κ < φ, és a határirány 360°·φ(κ − 1) -/
lemma van_irany (x : ℕ) : ∃ (m : ℕ) (κ : ℝ), 1 ≤ κ ∧ κ < φ ∧ KK x = κ * φ^m ∧
    HatarIrany (x+1) (360 * (φ * (κ - 1))) := by
  have g1 := one_lt_goldenRatio
  have hy : (1:ℝ) ≤ yy x := by exact_mod_cast yy_pos x
  have hx : (0:ℝ) ≤ x := by positivity
  have hK : 1 ≤ KK x := by unfold KK; nlinarith
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near hK g1
  have hp : (0:ℝ) < φ^m := pow_pos goldenRatio_pos _
  have hκ : KK x = KK x / φ^m * φ^m := by field_simp
  have k1 : 1 ≤ KK x / φ^m := (one_le_div hp).mpr h1
  have k2 : KK x / φ^m < φ := by rw [div_lt_iff₀ hp, mul_comm, ← pow_succ]; exact h2
  refine ⟨m, KK x / φ^m, k1, k2, hκ, ?_⟩
  rcases k1.eq_or_lt with h | h
  · have h3 : KK x = φ^m := by rw [hκ, ← h, one_mul]
    have h4 : KK 0 = φ^2 := by
      unfold KK; rw [yy_nulla]; push_cast; linear_combination -goldenRatio_sq
    have h5 : x = 0 := azonos_sor x 0 m 2 (by rw [h3, h4, mul_comm])
    subst h5
    rw [← h]; simpa using elso_irany
  · exact hatarirany x 0 m _ (by rw [pow_zero, mul_one]; exact hκ) h k2

/-- **1. TÉTEL.** Minden Wythoff-sornak van határiránya a [0°, 360°) tartományban, és különböző
soroké különböző (a 0° és a 360° azonosítása után is, mert 360° nem fordul elő). -/
theorem tetel_1 :
    (∀ r, 1 ≤ r → ∃ ϑ ∈ Set.Ico (0:ℝ) 360, HatarIrany r ϑ) ∧
    ∀ r s, 1 ≤ r → 1 ≤ s → ∀ ϑ, HatarIrany r ϑ → HatarIrany s ϑ → r = s := by
  have g0 := goldenRatio_pos
  have g1 := one_lt_goldenRatio
  have g3 := goldenRatio_sq
  constructor
  · intro r hr
    obtain ⟨x, rfl⟩ : ∃ x, r = x + 1 := ⟨r - 1, by omega⟩
    obtain ⟨m, κ, k1, k2, -, h⟩ := van_irany x
    refine ⟨_, ⟨?_, ?_⟩, h⟩
    · have := mul_nonneg g0.le (sub_nonneg.mpr k1); linarith
    · have : φ * (κ - 1) < φ * (φ - 1) := mul_lt_mul_of_pos_left (by linarith) g0
      nlinarith
  · intro r s hr hs ϑ h1 h2
    obtain ⟨x, rfl⟩ : ∃ x, r = x + 1 := ⟨r - 1, by omega⟩
    obtain ⟨x', rfl⟩ : ∃ x, s = x + 1 := ⟨s - 1, by omega⟩
    obtain ⟨m, κ, -, -, e, h⟩ := van_irany x
    obtain ⟨m', κ', -, -, e', h'⟩ := van_irany x'
    have a := tendsto_nhds_unique h h1
    have b := tendsto_nhds_unique h' h2
    have hκ : κ = κ' := by
      have : φ * (κ - 1) = φ * (κ' - 1) := by linarith
      have := mul_left_cancel₀ g0.ne' this
      linarith
    subst hκ
    rw [azonos_sor x x' m m' (by rw [e, e']; ring)]

/-- a Wythoff-tömb minden pozitív egészet pontosan egyszer tartalmaz -/
theorem wythoff_felbontas (v : ℕ) (hv : 1 ≤ v) : ∃! q : ℕ × ℕ, wsor (q.1+1) q.2 = v := by
  obtain ⟨x, n, h⟩ := fedes v hv
  refine ⟨(x, n), h, ?_⟩
  rintro ⟨x', n'⟩ h'
  obtain ⟨a, b⟩ := egyertelmu n' x' x n (h'.trans h.symm)
  exact Prod.ext a b

end WythoffSzektor

#print axioms WythoffSzektor.tetel_1
#print axioms WythoffSzektor.tetel_3
#print axioms WythoffSzektor.wythoff_felbontas
#print axioms WythoffSzektor.wsor_keplet
#print axioms WythoffSzektor.fedes
