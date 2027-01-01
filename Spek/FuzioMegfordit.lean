/-
  FuzioMegfordit.lean
  Mikor fordítható meg az SU(2)_k teljes fúziós mátrixa az egész számok fölött?

  Tétel (Dotti, ChatGPT/OpenAI, kézi bizonyítás, 2026-12-26): a J/2 spin teljes (k+1)×(k+1)-es fúziós mátrixa
  akkor és csak akkor megfordítható ℤ fölött, ha J+1 és k+2 relatív prímek.
  Következmény: a szigorúbb feltétel mellett is a φ a legkisebb pontarány.
  Az axióma („az első lehetséges művelet”): Molnár Gábor. Formalizálás: Opus (Claude, Anthropic).
-/
import Spek.AranyAxioma

namespace Megfordit

open Real Finset Matrix

/-! ### 1. A fúziós mátrix és sajátvektorai -/

/-- A teljes fúziós mátrix, ugyanazzal a szabállyal, mint a `Horizont.fuz`. -/
def N (k J : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := fun a c => if Horizont.adm k J a c then 1 else 0

lemma tel (θ : ℝ) (L n : ℕ) :
    2 * sin θ * ∑ i ∈ range n, sin (((L + 2 * i : ℕ) + 1 : ℝ) * θ) = cos (L * θ) - cos ((L + 2 * n : ℕ) * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 := cos_sub (((L + 2 * n : ℕ) + 1 : ℝ) * θ) θ
    have h2 := cos_add (((L + 2 * n : ℕ) + 1 : ℝ) * θ) θ
    have e1 : ((L + 2 * n : ℕ) + 1 : ℝ) * θ - θ = (L + 2 * n : ℕ) * θ := by ring
    have e2 : ((L + 2 * n : ℕ) + 1 : ℝ) * θ + θ = (L + 2 * (n + 1) : ℕ) * θ := by push_cast; ring
    rw [e1] at h1; rw [e2] at h2
    linarith

lemma sum_adm {k J a : ℕ} (hJ : J ≤ k) (ha : a ≤ k) (f : ℕ → ℝ) :
    ∑ c ∈ range (k + 1), (if Horizont.adm k J a c then f c else 0) =
      ∑ i ∈ range ((min (a + J) (2 * k - a - J) - ((a - J) + (J - a))) / 2 + 1), f (((a - J) + (J - a)) + 2 * i) := by
  rw [← sum_filter]
  symm
  refine sum_nbij (fun i => ((a - J) + (J - a)) + 2 * i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · unfold Horizont.adm; omega
  · intro i _ j _ h
    simp only at h; omega
  · intro c hc
    have hc := Finset.mem_filter.mp (Finset.mem_coe.mp hc)
    have hr := Finset.mem_range.mp hc.1
    have hc := hc.2
    unfold Horizont.adm at hc
    refine ⟨(c - ((a - J) + (J - a))) / 2, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    · simp only; omega

/-- A sajátvektor-egyenlet szorzat alakban. -/
lemma eigen {k J a r : ℕ} (hJ : J ≤ k) (ha : a ≤ k) {θ : ℝ} (hθ : ((k : ℝ) + 2) * θ = r * π) :
    sin θ * ∑ c ∈ range (k + 1), (if Horizont.adm k J a c then sin (((c : ℝ) + 1) * θ) else 0) =
      sin (((J : ℝ) + 1) * θ) * sin (((a : ℝ) + 1) * θ) := by
  rw [sum_adm hJ ha (fun c => sin (((c : ℝ) + 1) * θ))]
  set L := (a - J) + (J - a) with hL
  set U := min (a + J) (2 * k - a - J) with hU
  have t := tel θ L ((U - L) / 2 + 1)
  have e : L + 2 * ((U - L) / 2 + 1) = U + 2 := by omega
  rw [e] at t
  have cL : cos (L * θ) = cos (((a : ℝ) + 1) * θ - ((J : ℝ) + 1) * θ) := by
    rcases le_total J a with h | h
    · have : (L : ℝ) = a - J := by rw [hL, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
      rw [this]; congr 1; ring
    · have : (L : ℝ) = J - a := by rw [hL, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      rw [this, ← cos_neg]; congr 1; ring
  have cU : cos ((U + 2 : ℕ) * θ) = cos (((a : ℝ) + 1) * θ + ((J : ℝ) + 1) * θ) := by
    rcases le_total (a + J) (2 * k - a - J) with h | h
    · have : U = a + J := by omega
      rw [this]; congr 1; push_cast; ring
    · have h' : U + (a + J) = 2 * k := by omega
      have h2 : (U : ℝ) = 2 * k - (a + J) := by
        have : (U : ℝ) + (a + J) = 2 * k := by exact_mod_cast h'
        linarith
      have : ((U + 2 : ℕ) : ℝ) * θ = r * (2 * π) - (((a : ℝ) + 1) * θ + ((J : ℝ) + 1) * θ) := by
        push_cast; rw [h2]; linear_combination 2 * hθ
      rw [this, cos_nat_mul_two_pi_sub]
  rw [cL, cU, cos_sub, cos_add] at t
  linarith

/-- Az r-edik szög. -/
noncomputable def th (k : ℕ) (r : ℕ) : ℝ := ((r : ℝ) + 1) * π / (k + 2)

lemma th_eq (k r : ℕ) : ((k : ℝ) + 2) * th k r = ((r + 1 : ℕ) : ℝ) * π := by
  unfold th; push_cast; field_simp

lemma th_mem {k r : ℕ} (h : r < k + 1) : 0 < th k r ∧ th k r < π := by
  unfold th
  have hp := pi_pos
  have : (r : ℝ) + 1 < k + 2 := by exact_mod_cast (by omega : r + 1 < k + 2)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma sin_th {k r : ℕ} (h : r < k + 1) : 0 < sin (th k r) := sin_pos_of_pos_of_lt_pi (th_mem h).1 (th_mem h).2

/-- Az r-edik sajátérték. -/
noncomputable def lam (k J r : ℕ) : ℝ := sin (((J : ℝ) + 1) * th k r) / sin (th k r)

/-- Az r-edik sajátvektor. -/
noncomputable def vec (k r : ℕ) : Fin (k + 1) → ℝ := fun a => sin (((a : ℕ) + 1 : ℝ) * th k r)

/-- A valós mátrix. -/
noncomputable def NR (k J : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (N k J).map (Int.castRingHom ℝ)

lemma mulVec_vec {k J r : ℕ} (hJ : J ≤ k) (hr : r < k + 1) : NR k J *ᵥ vec k r = lam k J r • vec k r := by
  funext a
  have h := eigen hJ (by omega : (a : ℕ) ≤ k) (th_eq k r)
  have s := (sin_th hr).ne'
  have e : (NR k J *ᵥ vec k r) a =
      ∑ c ∈ range (k + 1), (if Horizont.adm k J a c then sin (((c : ℝ) + 1) * th k r) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => if Horizont.adm k J a c then sin (((c : ℝ) + 1) * th k r) else 0)]
    simp only [mulVec, dotProduct, NR, N, vec, map_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [e, Pi.smul_apply, smul_eq_mul]
  unfold lam vec
  rw [div_mul_eq_mul_div, eq_div_iff s, mul_comm]
  exact h

lemma vec_ne {k r : ℕ} (hr : r < k + 1) : vec k r ≠ 0 := by
  intro h
  have := congrFun h 0
  simp only [vec, Pi.zero_apply] at this
  have s := (sin_th hr).ne'
  apply s; simpa using this

lemma lam_one {k r : ℕ} (hr : r < k + 1) : lam k 1 r = 2 * cos (th k r) := by
  unfold lam
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, sin_two_mul]
  have := (sin_th hr).ne'
  field_simp

lemma lam_inj (k : ℕ) : Function.Injective fun r : Fin (k + 1) => lam k 1 r := by
  intro r s h
  simp only [lam_one r.2, lam_one s.2] at h
  have := injOn_cos ⟨(th_mem r.2).1.le, (th_mem r.2).2.le⟩ ⟨(th_mem s.2).1.le, (th_mem s.2).2.le⟩ (by linarith)
  unfold th at this
  have hp := pi_pos.ne'
  field_simp at this
  have : (r : ℕ) = s := by exact_mod_cast (by linarith : ((r : ℕ) : ℝ) = (s : ℕ))
  exact Fin.ext this

/-- **A determináns a sajátértékek szorzata.** -/
lemma det_eq {k J : ℕ} (hk : 1 ≤ k) (hJ : J ≤ k) : ((N k J).det : ℝ) = ∏ r ∈ range (k + 1), lam k J r := by
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun r a => vec k r a
  have li : LinearIndependent ℝ (fun r : Fin (k + 1) => vec k r) := by
    refine Module.End.eigenvectors_linearIndependent' (NR k 1).mulVecLin (fun r : Fin (k + 1) => lam k 1 r)
      (lam_inj k) _ fun r => ?_
    refine ⟨?_, vec_ne r.2⟩
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    exact mulVec_vec hk r.2
  have su : IsUnit S := linearIndependent_row_iff_isUnit.mp li
  have sd : S.det ≠ 0 := ((isUnit_iff_isUnit_det S).mp su).ne_zero
  have m : S * (NR k J)ᵀ = diagonal (fun r : Fin (k + 1) => lam k J r) * S := by
    ext r a
    have h := congrFun (mulVec_vec hJ r.2) a
    rw [diagonal_mul]
    refine Eq.trans ?_ h
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm (vec k r c) (NR k J a c)
  have d := congrArg det m
  rw [det_mul, det_mul, det_transpose, det_diagonal, mul_comm] at d
  have d' := mul_right_cancel₀ sd d
  rw [← Fin.prod_univ_eq_prod_range (fun r => lam k J r), ← d']
  unfold NR
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

/-! ### 2. A kritérium -/

lemma sin_mod (k l : ℕ) (i : ℕ) :
    |sin ((l : ℝ) * th k i)| = |sin (((l * (i + 1) % (k + 2) : ℕ) : ℝ) * (π / (k + 2)))| := by
  have h : (l * (i + 1) : ℕ) = (k + 2) * (l * (i + 1) / (k + 2)) + l * (i + 1) % (k + 2) := (Nat.div_add_mod _ _).symm
  set q := l * (i + 1) / (k + 2)
  set t := l * (i + 1) % (k + 2)
  have h' : (l : ℝ) * (i + 1) = (k + 2) * q + t := by exact_mod_cast h
  have : (l : ℝ) * th k i = t * (π / (k + 2)) + q * π := by
    unfold th
    have : (l : ℝ) * ((i + 1) * π / (k + 2)) = (l * (i + 1)) * π / (k + 2) := by ring
    rw [this, h']; field_simp; ring
  rw [this, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma prod_coprime {k l : ℕ} (hc : Nat.Coprime l (k + 2)) :
    ∏ i ∈ range (k + 1), |sin ((l : ℝ) * th k i)| = ∏ i ∈ range (k + 1), |sin (th k i)| := by
  have nz : ∀ i ∈ range (k + 1), l * (i + 1) % (k + 2) ≠ 0 := by
    intro i hi h
    have := (hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))
    have := Nat.le_of_dvd (by omega) this
    rw [mem_range] at hi; omega
  have lt : ∀ i, l * (i + 1) % (k + 2) < k + 2 := fun i => Nat.mod_lt _ (by omega)
  have maps : ∀ i ∈ range (k + 1), l * (i + 1) % (k + 2) - 1 ∈ range (k + 1) := by
    intro i hi
    have := nz i hi; have := lt i
    rw [mem_range]; omega
  have inj : Set.InjOn (fun i => l * (i + 1) % (k + 2) - 1) (range (k + 1) : Set ℕ) := by
    intro i hi j hj h
    have hi' := nz i (by simpa using hi)
    have hj' := nz j (by simpa using hj)
    simp only at h
    have e : l * (i + 1) ≡ l * (j + 1) [MOD (k + 2)] := by unfold Nat.ModEq; omega
    have e2 := Nat.ModEq.cancel_left_of_coprime hc.symm e
    simp only [coe_range, Set.mem_Iio] at hi hj
    unfold Nat.ModEq at e2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    omega
  refine prod_nbij (fun i => l * (i + 1) % (k + 2) - 1) maps inj
    (surjOn_of_injOn_of_card_le _ maps inj le_rfl) fun i hi => ?_
  rw [sin_mod]
  congr 2
  have p : 1 ≤ l * (i + 1) % (k + 2) := Nat.one_le_iff_ne_zero.mpr (nz i hi)
  unfold th
  rw [Nat.cast_sub p]; push_cast; ring

/-- **Dotti tétele.** A teljes fúziós mátrix pontosan akkor fordítható meg az egész számok fölött,
ha J+1 és k+2 relatív prímek. -/
theorem unit_iff_coprime {k J : ℕ} (hk : 1 ≤ k) (hJ : J ≤ k) :
    IsUnit (N k J).det ↔ Nat.Coprime (J + 1) (k + 2) := by
  have hd := det_eq hk hJ
  constructor
  · intro hu
    by_contra hc
    set g := Nat.gcd (J + 1) (k + 2) with hg
    have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have g2 : 2 ≤ g := by
      have : g ≠ 1 := hc
      omega
    obtain ⟨s, hs⟩ := Nat.gcd_dvd_right (J + 1) (k + 2)
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left (J + 1) (k + 2)
    rw [← hg] at hs ht
    have s0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h] at hs; omega
      · exact h
    have sm : s < k + 2 := by nlinarith
    have z : lam k J (s - 1) = 0 := by
      have : ((J : ℝ) + 1) * th k (s - 1) = (t : ℕ) * π := by
        unfold th
        have a : ((J : ℝ) + 1) = g * t := by exact_mod_cast ht
        have b : ((k : ℝ) + 2) = g * s := by exact_mod_cast hs
        have c : (((s - 1 : ℕ) : ℝ) + 1) = s := by rw [Nat.cast_sub s0]; push_cast; ring
        have g' : (g : ℝ) ≠ 0 := by exact_mod_cast g0.ne'
        have s' : (s : ℝ) ≠ 0 := by exact_mod_cast s0.ne'
        rw [a, b, c]; field_simp
      unfold lam
      rw [this, sin_nat_mul_pi, zero_div]
    rw [prod_eq_zero (mem_range.mpr (by omega : s - 1 < k + 1)) z] at hd
    have : (N k J).det = 0 := by exact_mod_cast hd
    rw [this] at hu
    exact not_isUnit_zero hu
  · intro hc
    have p : ∏ i ∈ range (k + 1), |sin (th k i)| ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => abs_ne_zero.mpr (sin_th (mem_range.mp hi)).ne'
    have h := prod_coprime hc
    have : |((N k J).det : ℝ)| = 1 := by
      rw [hd, abs_prod]
      unfold lam
      simp_rw [abs_div]
      rw [prod_div_distrib]
      push_cast at h
      rw [h, div_self p]
    rw [Int.isUnit_iff_abs_eq]
    exact_mod_cast this

/-! ### 3. A szigorúbb „első pont” -/

/-- Megfordítható egész mátrix nem nulla sajátértékének a reciproka algebrai egész. -/
lemma inv_integral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hu : IsUnit M.det) {d : ℝ} (hd : d ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) (h : M.map (Int.castRingHom ℝ) *ᵥ v = d • v) : IsIntegral ℤ d⁻¹ := by
  have i1 : M⁻¹ * M = 1 := nonsing_inv_mul M hu
  have i2 : (M⁻¹).map (Int.castRingHom ℝ) * M.map (Int.castRingHom ℝ) = 1 := by
    rw [← Matrix.map_mul, i1]; simp
  have e : (M⁻¹).map (Int.castRingHom ℝ) *ᵥ v = d⁻¹ • v := by
    have := congrArg ((M⁻¹).map (Int.castRingHom ℝ) *ᵥ ·) h
    simp only [mulVec_mulVec, i2, one_mulVec, mulVec_smul] at this
    rw [eq_inv_smul_iff₀ hd]; exact this.symm
  refine ⟨(M⁻¹).charpoly, charpoly_monic _, ?_⟩
  rw [← Polynomial.eval_map, show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl, ← charpoly_map, eval_charpoly]
  refine exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [sub_mulVec, e]
  ext i
  simp [scalar_apply]

/-- A pontok aránya, ha a TELJES számlálás visszafejthető. -/
def SzigoruPontok : Set ℝ :=
  {d | 1 < d ∧ ∃ k J : ℕ, 1 ≤ k ∧ J ≤ k ∧ IsUnit (N k J).det ∧ d = Arany.qd k J}

lemma qd_lam (k J : ℕ) : Arany.qd k J = lam k J 0 := by
  unfold Arany.qd lam th; simp

lemma strict_sub : SzigoruPontok ⊆ Arany.Pontok := by
  rintro d ⟨h1, k, J, hk, hJ, hu, rfl⟩
  refine ⟨h1, ?_, k, J, hk, hJ, rfl⟩
  have h := mulVec_vec (r := 0) hJ (by omega)
  rw [← qd_lam] at h
  exact inv_integral hu (by linarith) (vec_ne (by omega)) h

/-- **A szigorúbb feltétel mellett is a φ az első.** -/
theorem first_point_strict : IsLeast SzigoruPontok goldenRatio := by
  refine ⟨⟨one_lt_goldenRatio, 3, 1, by norm_num, by norm_num, ?_, ?_⟩, fun d hd => Arany.first_point.2 (strict_sub hd)⟩
  · exact (unit_iff_coprime (by norm_num) (by norm_num)).mpr (by decide)
  · rw [Arany.qd_one, ← Horizont.dimHalf_three]; rfl

/-- **Ellenpélda (Dotti).** k = 10, J = 1: az arány reciproka algebrai egész, a teljes mátrix mégsem fordítható meg.
A korábbi feltétel tehát gyengébb volt. -/
theorem unit_not_enough : IsIntegral ℤ (Arany.qd 10 1)⁻¹ ∧ ¬ IsUnit (N 10 1).det := by
  constructor
  · have c : Arany.qd 10 1 ^ 2 = 2 + √3 := by
      rw [Arany.qd_one, mul_pow, cos_sq]
      rw [show 2 * (π / (((10 : ℕ) : ℝ) + 2)) = π / 6 by push_cast; ring, cos_pi_div_six]; ring
    have s : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have q : Arany.qd 10 1 ≠ 0 := by
      intro h; rw [h] at c; have := sqrt_nonneg 3; nlinarith
    have r : Arany.qd 10 1 ^ 4 - 4 * Arany.qd 10 1 ^ 2 + 1 = 0 := by
      rw [show Arany.qd 10 1 ^ 4 = (Arany.qd 10 1 ^ 2) ^ 2 by ring, c]; nlinarith
    refine ⟨Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 1, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
    field_simp
    linarith
  · rw [unit_iff_coprime (by norm_num) (by norm_num)]; decide

/-- A négy egyenlő arányú eset mind megfordítható: az egyenlőség egymagában most sem választ. -/
theorem four_survive : IsUnit (N 3 1).det ∧ IsUnit (N 6 2).det ∧ IsUnit (N 8 2).det ∧ IsUnit (N 10 4).det := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [unit_iff_coprime (by norm_num) (by norm_num)] <;> decide

/-- **Gábor válasza a szigorúbb alakban.** -/
theorem first_operation_strict {b d : ℝ} (hb : IsLeast Arany.Lepesek b) (hd : IsLeast SzigoruPontok d) :
    b = goldenRatio ∧ d = goldenRatio ∧ Termikus.lepes b = 1 / Arany.pontK d := by
  have e1 := hb.unique Arany.first_step
  have e2 := hd.unique first_point_strict
  exact ⟨e1, e2, (Arany.step_is_point_iff hb.1.1 hd.1.1).mpr (e1.trans e2.symm)⟩

end Megfordit

#print axioms Megfordit.unit_iff_coprime
#print axioms Megfordit.first_point_strict
#print axioms Megfordit.unit_not_enough
#print axioms Megfordit.four_survive
#print axioms Megfordit.first_operation_strict
