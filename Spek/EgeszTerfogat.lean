/-
  EgeszTerfogat.lean
  Dotti (ChatGPT, OpenAI) 2026-12-26-i kézi tételei a tágulásról és a gerinc hídjáról, Leanben.

  1. A híd: W = (u−v)²/(uv). A gerinc axiómája pontosan a W = 1 pillanat.
  2. Az egy aranylépésenként mért térfogat mindig egész: páros lépésnél 5F², páratlannál L².
  3. A méretben egylépésenként pontosan egy forduló van (előbb lassul, aztán gyorsul); kétlépésenként ez elvész.
  4. Kiválasztás: ha az egyenletes időközönként mért térfogat mindig egész, a legkisebb lehetséges ritmus a φ,
     akármilyen egységben mérünk.

  Az irány: Molnár Gábor. A tételek és kézi bizonyításuk: Dotti. A V ∝ sinh² jelölt és a formalizálás: Opus (Claude,
  Anthropic). A 3. pont elemi (harmadfokú) bizonyítása és a 4. pont T-invariáns bizonyítása Opusé.
  Nem állítjuk, hogy a világegyetem térfogata egész számokban nő.
-/
import Spek.Gerinc
import Spek.EgySzabalyTagulas

namespace EgeszTerfogat

open Real
set_option autoImplicit false

/-! ### 1. A híd a gerinc és a tágulás között -/

/-- A normált térfogat: a két irány különbségének négyzete, a megmaradóban mérve. -/
noncomputable def W (u v : ℝ) : ℝ := (u - v) ^ 2 / (u * v)

/-- **A sötét energia aránya a sebesség négyzete:** ((u−v)/(u+v))² = W/(W+4). -/
theorem hid {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    W u v + 4 = (u + v) ^ 2 / (u * v) ∧ ((u - v) / (u + v)) ^ 2 = W u v / (W u v + 4) := by
  have p := mul_pos hu hv
  have e : W u v + 4 = (u + v) ^ 2 / (u * v) := by unfold W; field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]; unfold W; field_simp

/-- **A gerinc axiómája pontosan az első térfogategység:** u − v = √(uv) akkor és csak akkor, ha W = 1. -/
theorem axioma_iff {u v : ℝ} (hv : 0 < v) (h : v < u) : u - v = √(u * v) ↔ W u v = 1 := by
  have p := mul_pos (hv.trans h) hv
  have s := Real.sq_sqrt p.le
  have s0 := Real.sqrt_pos.mpr p
  unfold W
  rw [div_eq_one_iff_eq p.ne']
  constructor
  · intro e; rw [e, s]
  · intro e
    have : (u - v) ^ 2 = √(u * v) ^ 2 := by rw [e, s]
    exact (pow_left_inj₀ (by linarith) s0.le two_ne_zero).mp this

/-! ### 2. Az egész térfogat -/

/-- A térfogat aranylépésenként: W(n) = 4·sinh²(n·ln φ) = L(2n) − 2. -/
def w (n : ℕ) : ℤ := (Egyseg.luc (2 * n) : ℤ) - 2

lemma luc2 (n : ℕ) : (Egyseg.luc (2 * (n + 2)) : ℤ) = 3 * Egyseg.luc (2 * (n + 1)) - Egyseg.luc (2 * n) := by
  have a : Egyseg.luc (2 * n + 2) = Egyseg.luc (2 * n) + Egyseg.luc (2 * n + 1) := rfl
  have b : Egyseg.luc (2 * n + 3) = Egyseg.luc (2 * n + 1) + Egyseg.luc (2 * n + 2) := rfl
  have c : Egyseg.luc (2 * n + 4) = Egyseg.luc (2 * n + 2) + Egyseg.luc (2 * n + 3) := rfl
  rw [show 2 * (n + 2) = 2 * n + 4 by ring, show 2 * (n + 1) = 2 * n + 2 by ring]
  omega

/-- **Egyetlen szabály:** 0, 1, 5, 16, 45, 121, … -/
theorem w_szabaly : w 0 = 0 ∧ w 1 = 1 ∧ ∀ n, w (n + 2) = 3 * w (n + 1) - w n + 2 := by
  refine ⟨by decide, by decide, fun n => ?_⟩
  unfold w; rw [luc2]; ring

/-- W(n) valóban 4·sinh²(n·ln φ). -/
theorem w_sinh (n : ℕ) : (w n : ℝ) = 4 * sinh (n * log goldenRatio) ^ 2 := by
  have p := goldenRatio_pos
  have e1 : exp (n * log goldenRatio) = goldenRatio ^ n := by rw [← log_pow, exp_log (pow_pos p _)]
  have q : (goldenRatio ^ n)⁻¹ ^ 2 = goldenConj ^ (2 * n) := by
    rw [← inv_pow, inv_goldenRatio, ← pow_mul, mul_comm n 2, pow_mul, pow_mul, neg_sq]
  have r : goldenRatio ^ n * (goldenRatio ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos p n).ne'
  unfold w; push_cast
  rw [Egyseg.binet_L, sinh_eq, exp_neg, e1, ← q, mul_comm 2 n, pow_mul]
  linear_combination (2 : ℝ) * r

/-- **Páros lépésnél öt Fibonacci-négyzet, páratlannál Lucas-négyzet.** -/
theorem w_negyzet (m : ℕ) :
    w (2 * m) = 5 * (Nat.fib (2 * m) : ℤ) ^ 2 ∧ w (2 * m + 1) = (Egyseg.luc (2 * m + 1) : ℤ) ^ 2 := by
  have pm : ∀ n : ℕ, goldenRatio ^ n * goldenConj ^ n = (-1) ^ n := fun n => by
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  have s5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 : (√5 : ℝ) ≠ 0 := by positivity
  constructor
  · have h : ((w (2 * m) : ℤ) : ℝ) = ((5 * (Nat.fib (2 * m) : ℤ) ^ 2 : ℤ) : ℝ) := by
      unfold w; push_cast
      have := pm (2 * m)
      rw [pow_mul (-1 : ℝ)] at this
      have f : 5 * (Nat.fib (2 * m) : ℝ) ^ 2 = (goldenRatio ^ (2 * m) - goldenConj ^ (2 * m)) ^ 2 := by
        rw [Egyseg.binet_F, div_pow, s5]; ring
      rw [f, Egyseg.binet_L, pow_mul' _ 2 (2 * m), pow_mul' _ 2 (2 * m)]
      norm_num at this
      linear_combination (2 : ℝ) * this
    exact_mod_cast h
  · have h : ((w (2 * m + 1) : ℤ) : ℝ) = (((Egyseg.luc (2 * m + 1) : ℤ) ^ 2 : ℤ) : ℝ) := by
      unfold w; push_cast
      have := pm (2 * m + 1)
      rw [pow_succ (-1 : ℝ), pow_mul (-1 : ℝ)] at this
      rw [Egyseg.binet_L, Egyseg.binet_L, pow_mul' _ 2 (2 * m + 1), pow_mul' _ 2 (2 * m + 1)]
      norm_num at this
      linear_combination (-2 : ℝ) * this
    exact_mod_cast h

/-! ### 3. A forduló az egész lépések között -/

lemma w_nov (n : ℕ) : 0 ≤ w n ∧ w n + 1 ≤ w (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [w_szabaly.2.2 n]; omega

/-- A lineáris méret: a térfogat köbgyöke. -/
noncomputable def A (n : ℕ) : ℝ := (w n : ℝ) ^ (1 / 3 : ℝ)

lemma A_nonneg (n : ℕ) : 0 ≤ A n := Real.rpow_nonneg (by exact_mod_cast (w_nov n).1) _

lemma A_kob (n : ℕ) : A n ^ 3 = w n := by
  have : (0 : ℝ) ≤ w n := by exact_mod_cast (w_nov n).1
  unfold A
  rw [← Real.rpow_natCast, ← Real.rpow_mul this]; norm_num

/-- Ha z³ > (2y − x)³, akkor x + z > 2y. -/
lemma domboru {x y z : ℝ} (h : (2 * y - x) ^ 3 < z ^ 3) : 2 * y < x + z := by
  have := lt_of_pow_lt_pow_left₀' h
  linarith
where
  lt_of_pow_lt_pow_left₀' {a b : ℝ} (h : a ^ 3 < b ^ 3) : a < b := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp h

/-- **Pontosan egy forduló, aranylépésenként:** az első lépésnél a tágulás lassul, onnantól mindig gyorsul. -/
theorem egy_fordulo : A 0 + A 2 < 2 * A 1 ∧ ∀ n, 1 ≤ n → 2 * A (n + 1) < A n + A (n + 2) := by
  have w2 : w 2 = 5 := by decide
  have w3 : w 3 = 16 := by decide
  have a0 := A_kob 0; have a1 := A_kob 1; have a2 := A_kob 2; have a3 := A_kob 3
  rw [w_szabaly.1] at a0; rw [w_szabaly.2.1] at a1; rw [w2] at a2; rw [w3] at a3
  push_cast at a0 a1 a2 a3
  have o : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have e0 : A 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp a0
  have e1 : A 1 = 1 := o.injective (by simpa using a1)
  have b2 : A 2 < 7 / 4 := o.lt_iff_lt.mp (by show A 2 ^ 3 < (7 / 4 : ℝ) ^ 3; rw [a2]; norm_num)
  have b3 : 5 / 2 < A 3 := o.lt_iff_lt.mp (by show (5 / 2 : ℝ) ^ 3 < A 3 ^ 3; rw [a3]; norm_num)
  refine ⟨by rw [e0, e1]; linarith, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    show 2 * A 2 < A 1 + A 3
    rw [e1]; linarith
  · -- n ≥ 2: W(n+1) ≤ 4·W(n)
    have key : ∀ m, w (m + 3) ≤ 4 * w (m + 2) := by
      intro m
      have r := w_szabaly.2.2 (m + 1)
      have k := w_szabaly.2.2 m
      have g := w_nov m
      have g1 := w_nov (m + 1)
      have : m = 0 ∨ 1 ≤ m := by omega
      rcases this with rfl | hm
      · decide
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have g0 := w_nov j
        rw [show j + 1 + 3 = j + 1 + 1 + 2 by ring, r, show j + 1 + 1 + 1 = j + 1 + 2 by ring]
        omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have r := w_szabaly.2.2 (m + 2)
    have r' : (w (m + 2 + 2) : ℝ) = 3 * w (m + 2 + 1) - w (m + 2) + 2 := by exact_mod_cast r
    have k' : (w (m + 2 + 1) : ℝ) ≤ 4 * w (m + 2) := by exact_mod_cast key m
    rw [← A_kob, ← A_kob, ← A_kob] at r'
    rw [← A_kob, ← A_kob] at k'
    have x0 := A_nonneg (m + 2)
    have y0 := A_nonneg (m + 2 + 1)
    have xy : A (m + 2) ≤ A (m + 2 + 1) := by
      refine o.le_iff_le.mp ?_
      show A (m + 2) ^ 3 ≤ A (m + 2 + 1) ^ 3
      rw [A_kob, A_kob]; exact_mod_cast (by linarith [(w_nov (m + 2)).2] : w (m + 2) ≤ w (m + 2 + 1))
    apply domboru
    rw [r']
    generalize A (m + 2) = x at *
    generalize A (m + 2 + 1) = y at *
    -- 5y² − 12xy + 6x² ≤ 0, mert x ≥ (3/5)·y
    have t : 3 / 5 * y ≤ x := by
      by_contra c
      push Not at c
      have : x ^ 3 < (3 / 5 * y) ^ 3 := pow_lt_pow_left₀ c x0 (by norm_num)
      nlinarith [pow_nonneg y0 3]
    have q : 5 * y ^ 2 - 12 * x * y + 6 * x ^ 2 ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr xy)]
    nlinarith [mul_nonneg y0 (neg_nonneg.mpr q)]

/-- **Kétlépésenként a lassulás elvész:** már az első különbség is gyorsuló. -/
theorem ketlepes : 2 * A 2 < A 0 + A 4 := by
  have w4 : w 4 = 45 := by decide
  have w2 : w 2 = 5 := by decide
  have a0 := A_kob 0; have a2 := A_kob 2; have a4 := A_kob 4
  rw [w_szabaly.1] at a0; rw [w2] at a2; rw [w4] at a4
  push_cast at a0 a2 a4
  have e0 : A 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp a0
  apply domboru
  rw [e0, a4, sub_zero, mul_pow, a2]; norm_num

/-! ### 4. A kiválasztás -/

/-- Ha egy racionális szám minden hatványa ugyanazzal az egésszel szorozva egész, akkor maga is egész. -/
lemma egesz_ha {T : ℚ} {m : ℤ} (hm : m ≠ 0) (h : ∀ k : ℕ, ∃ z : ℤ, (m : ℚ) * T ^ k = z) : ∃ z : ℤ, T = z := by
  have d : ∀ k : ℕ, (T.den : ℤ) ^ k ∣ m := by
    intro k
    obtain ⟨z, hz⟩ := h k
    have q0 : (T.den : ℚ) ≠ 0 := by exact_mod_cast T.den_nz
    have e : m * T.num ^ k = z * (T.den : ℤ) ^ k := by
      have : (m : ℚ) * T.num ^ k = z * (T.den : ℚ) ^ k := by
        rw [← hz, mul_assoc, ← mul_pow, Rat.mul_den_eq_num]
      exact_mod_cast this
    have c : IsCoprime ((T.den : ℤ) ^ k) (T.num ^ k) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      simpa [Int.gcd] using T.reduced
    exact c.dvd_of_dvd_mul_right ⟨z, by rw [e]; ring⟩
  have one : T.den = 1 := by
    by_contra c
    have two : 2 ≤ T.den := by have := T.den_pos; omega
    have b := Int.natAbs_dvd_natAbs.mpr (d m.natAbs)
    have l := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) b
    rw [Int.natAbs_pow, Int.natAbs_natCast] at l
    have : m.natAbs < T.den ^ m.natAbs := Nat.lt_pow_self two
    omega
  exact ⟨T.num, by rw [← Rat.num_div_den T, one]; simp⟩

/-- A térfogat egyenletes időközönként, tetszőleges C egységben. -/
noncomputable def V (C k : ℝ) (n : ℕ) : ℝ := C * (k ^ (2 * n) + (k ^ (2 * n))⁻¹ - 2)

lemma V_szabaly (C : ℝ) {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (k ^ 2 + (k ^ 2)⁻¹) * V C k (n + 1) = V C k (n + 2) + V C k n - 2 * V C k 1 := by
  have : k ≠ 0 := hk.ne'
  unfold V
  rw [show 2 * (n + 2) = 2 * n + 4 by ring, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_add]
  field_simp; ring

/-- **Kiválasztás (Dotti).** Ha a térfogat egyenletes időközönként mérve mindig egész, akármilyen egységben, akkor
T = k² + 1/k² egész, és a ritmus legalább φ. -/
theorem kivalasztas {C k : ℝ} (hC : 0 < C) (hk : 1 < k) (h : ∀ n : ℕ, ∃ z : ℤ, V C k n = z) :
    (∃ t : ℤ, k ^ 2 + (k ^ 2)⁻¹ = t) ∧ goldenRatio ≤ k := by
  have k0 : 0 < k := by linarith
  have k2 : 1 < k ^ 2 := by nlinarith
  have i0 : 0 < (k ^ 2)⁻¹ := by positivity
  have ii : k ^ 2 * (k ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  set T := k ^ 2 + (k ^ 2)⁻¹ with hT
  have T2 : 2 < T := by nlinarith [sq_nonneg (k ^ 2 - 1), mul_pos (sub_pos.mpr k2) i0]
  obtain ⟨m, hm⟩ := h 1
  obtain ⟨m2, hm2⟩ := h 2
  have v0 : V C k 0 = 0 := by simp [V]; right; norm_num
  have v1 : V C k 1 = C * (T - 2) := by simp [V, hT]
  have mpos : (0 : ℝ) < m := by rw [← hm, v1]; exact mul_pos hC (by linarith)
  have m0 : m ≠ 0 := by rintro rfl; simp at mpos
  -- T racionális
  have r0 := V_szabaly C k0 0
  simp only [zero_add] at r0
  rw [← hT, v0, hm, hm2] at r0
  have Tq : T = (((m2 : ℚ) - 2 * m) / m : ℚ) := by
    push_cast; rw [eq_div_iff mpos.ne']; linarith
  -- T·(egész kombináció) egész marad
  let M : AddSubgroup ℝ := AddSubgroup.closure (Set.range (V C k))
  have M_egesz : ∀ x ∈ M, ∃ z : ℤ, x = z := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
    | neg x _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; ring⟩
  have VM : ∀ n, V C k n ∈ M := fun n => AddSubgroup.subset_closure ⟨n, rfl⟩
  have TM : ∀ x ∈ M, T * x ∈ M := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rcases n with _ | n
      · rw [v0, mul_zero]; exact M.zero_mem
      · rw [V_szabaly C k0 n, two_mul]
        exact M.sub_mem (M.add_mem (VM _) (VM _)) (M.add_mem (VM _) (VM _))
    | zero => rw [mul_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact M.neg_mem hx
  have pw : ∀ j : ℕ, T ^ j * m ∈ M := by
    intro j
    induction j with
    | zero => rw [pow_zero, one_mul, ← hm]; exact VM 1
    | succ j ih => rw [pow_succ', mul_assoc]; exact TM _ ih
  obtain ⟨t, ht⟩ := egesz_ha (T := ((m2 : ℚ) - 2 * m) / m) m0 (fun j => by
    obtain ⟨z, hz⟩ := M_egesz _ (pw j)
    refine ⟨z, ?_⟩
    rw [Tq] at hz
    have : ((m : ℚ) * (((m2 : ℚ) - 2 * m) / m) ^ j : ℚ) = (z : ℚ) := by
      have hz' : (((((m2 : ℚ) - 2 * m) / m : ℚ) ^ j * m : ℚ) : ℝ) = ((z : ℚ) : ℝ) := by push_cast; push_cast at hz; exact hz
      rw [mul_comm]; exact_mod_cast hz'
    exact this)
  have Tt : T = t := by rw [Tq, ht]; push_cast; rfl
  refine ⟨⟨t, Tt⟩, ?_⟩
  -- T ≥ 3, ezért k ≥ φ
  have t3 : 3 ≤ t := by
    have : (2 : ℝ) < t := by rw [← Tt]; exact T2
    have : (2 : ℤ) < t := by exact_mod_cast this
    omega
  have T3 : 3 ≤ T := by rw [Tt]; exact_mod_cast t3
  have g := goldenRatio_sq
  have gp := goldenRatio_pos
  have o := one_lt_goldenRatio
  by_contra c
  push Not at c
  have kk : k ^ 2 < goldenRatio + 1 := by nlinarith
  -- (k² − φ²)(k² − φ⁻²) < 0 ⇒ k⁴ < 3k² − 1
  have : k ^ 2 * T = k ^ 4 + 1 := by rw [hT, mul_add, ii]; ring
  have a : (k ^ 2 - (goldenRatio + 1)) * (k ^ 2 - (2 - goldenRatio)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

/-- **A legkisebb eléri:** φ-nél a térfogat C = 1 egységben minden lépésben egész. -/
theorem fi_egesz (n : ℕ) : ∃ z : ℤ, V 1 goldenRatio n = z := by
  refine ⟨w n, ?_⟩
  have q : (goldenRatio ^ (2 * n))⁻¹ = goldenConj ^ (2 * n) := by
    rw [← inv_pow, inv_goldenRatio, pow_mul, pow_mul, neg_sq]
  unfold V w; push_cast; rw [q, Egyseg.binet_L]; ring

end EgeszTerfogat

#print axioms EgeszTerfogat.hid
#print axioms EgeszTerfogat.axioma_iff
#print axioms EgeszTerfogat.w_szabaly
#print axioms EgeszTerfogat.w_sinh
#print axioms EgeszTerfogat.w_negyzet
#print axioms EgeszTerfogat.egy_fordulo
#print axioms EgeszTerfogat.ketlepes
#print axioms EgeszTerfogat.kivalasztas
#print axioms EgeszTerfogat.fi_egesz
