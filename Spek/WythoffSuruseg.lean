/-
  Prímmentes primitív Wythoff-sorok pontos sűrűsége: a prímcikk 2. tételének (b) és (c) része.
  Opus (Opus_R36), 2027-01-01/02. Cikk: Molnár G., 10.5281/zenodo.25871835, 2. tétel.
  Kézi bizonyítás: (b) Sol-6, (c) Dotti. A gépi út két helyen eltér a kézitől:
   * az egyenletes eloszlást Fibonacci-hosszú szakaszokkal és Hermite azonosságával bizonyítjuk;
   * a farok helyett minden d-re és N-re egyenletes 7N/d² korlát áll, és erre Tannery tétele adja a határértéket.

  FŐ KIMONDÁSOK (a fájl végén, a PrimmentesSugar.lean M, r0, t0, va, vb adataival):
   * tetel_2b        : a kiválasztott primitív sorok természetes sűrűsége pontosan δ_M;
   * tetel_2b_arany  : a kongruenciáknak eleget tevő sorok közt a primitívek aránya ∏_{p∤M}(1 − p⁻²);
   * tetel_2c        : az egységszorzós család sűrűsége φ(M)·δ_M;
   * tetel_2c_primmentes : e család r > 2521 indexű soraiban nincs prím;
   * tetel_2c_diszjunkt  : különböző u-hoz különböző osztály tartozik;
   * deltaM_ertek, fiM, csaladsuruseg_ertek : a számértékek.
-/
import Mathlib
import Spek.PrimmentesSugar

open Finset Filter Topology Real
open scoped goldenRatio

namespace WythoffSuruseg

/-- teljes maradékrendszer: k ↦ k·p permutálja a maradékokat, ha (p, B) = 1 -/
lemma sum_perm (B p : ℕ) (hB : 0 < B) (hp : Nat.Coprime p B) (f : ℕ → ℤ) :
    ∑ k ∈ range B, f (k * p % B) = ∑ k ∈ range B, f k := by
  have hinj : Set.InjOn (fun k => k * p % B) (range B : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h1 : a * p ≡ b * p [MOD B] := hab
    have h2 := Nat.ModEq.cancel_right_of_coprime (by simpa [Nat.coprime_comm] using hp.symm) h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 ha hb
  have himg : (range B).image (fun k => k * p % B) = range B := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hB)
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj]

/-- Hermite-azonosság kp/B alakban -/
lemma sum_floor_kp (B p : ℕ) (hB : 0 < B) (hp : Nat.Coprime p B) (z : ℝ) :
    ((∑ k ∈ range B, ⌊z + (k * p : ℝ) / B⌋ : ℤ) : ℝ)
      = ⌊(B : ℝ) * z⌋ + ∑ k ∈ range B, ((k * p : ℝ) / B) - ((B : ℝ) - 1) / 2 := by
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have h1 : ∀ k ∈ range B, ⌊z + (k * p : ℝ) / B⌋
      = ⌊z + ((k * p % B : ℕ) : ℝ) / B⌋ + ((k * p / B : ℕ) : ℤ) := by
    intro k _
    rw [← Int.floor_add_natCast]
    congr 1
    have : ((k * p : ℕ) : ℝ) = (B : ℝ) * ((k * p / B : ℕ) : ℝ) + ((k * p % B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (k * p) B).symm
    push_cast at this ⊢
    rw [this]; field_simp; ring
  have h2 : ∀ k ∈ range B, ((k * p / B : ℕ) : ℝ) = (k * p : ℝ) / B - ((k * p % B : ℕ) : ℝ) / B := by
    intro k _
    have : ((k * p : ℕ) : ℝ) = (B : ℝ) * ((k * p / B : ℕ) : ℝ) + ((k * p % B : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (k * p) B).symm
    push_cast at this ⊢
    rw [this]; field_simp; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    sum_perm B p hB hp (fun j => ⌊z + (j : ℝ) / B⌋)]
  have h3 : ∑ i ∈ range B, ⌊z + (i : ℝ) / B⌋ = ⌊(B : ℝ) * z⌋ := Int.sum_floor_add_div _ _
  rw [h3]
  have h4 : ∑ k ∈ range B, (((k * p / B : ℕ) : ℤ) : ℝ)
      = ∑ k ∈ range B, ((k * p : ℝ) / B) - ((B : ℝ) - 1) / 2 := by
    have h5 : ∑ k ∈ range B, ((k * p % B : ℕ) : ℤ) = ∑ k ∈ range B, (k : ℤ) :=
      sum_perm B p hB hp (fun j => (j : ℤ))
    have h6 : (∑ k ∈ range B, ((k * p % B : ℕ) : ℝ)) = (B : ℝ) * ((B : ℝ) - 1) / 2 := by
      have h7 : ((∑ k ∈ range B, ((k * p % B : ℕ) : ℤ) : ℤ) : ℝ) = ((∑ k ∈ range B, (k : ℤ) : ℤ) : ℝ) := by
        rw [h5]
      simp only [Int.cast_sum, Int.cast_natCast] at h7
      have h8 : ∀ n : ℕ, (∑ k ∈ range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [← h8 B, ← h7]
    calc ∑ k ∈ range B, (((k * p / B : ℕ) : ℤ) : ℝ)
        = ∑ k ∈ range B, ((k * p : ℝ) / B - ((k * p % B : ℕ) : ℝ) / B) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← h2 k hk, Int.cast_natCast]
      _ = _ := by
          have h9 : ∑ k ∈ range B, ((k * p % B : ℕ) : ℝ) / B = ((B : ℝ) - 1) / 2 := by
            rw [← Finset.sum_div, h6]; field_simp
          rw [Finset.sum_sub_distrib, h9]
  rw [Int.cast_add, Int.cast_sum, h4]; ring

/-- egy F(n+1) hosszú szakaszon a törtrészek összege B/2, legfeljebb 3 eltéréssel -/
lemma blokk (n : ℕ) (c : ℝ) :
    |∑ k ∈ range (Nat.fib (n+1)), Int.fract (c + k * φ) - (Nat.fib (n+1) : ℝ) / 2| ≤ 4 := by
  set B := Nat.fib (n+1) with hBdef
  set p := Nat.fib (n+2) with hpdef
  have hB : 0 < B := Nat.fib_pos.mpr (by omega)
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hcop : Nat.Coprime p B := (Nat.fib_coprime_fib_succ (n+1)).symm
  -- |kφ − kp/B| ≤ 1/B
  have herr : |(p:ℝ) - φ * B| ≤ 1 / B := by
    have h1 : (p:ℝ) - φ * B = ψ ^ (n+1) := fib_succ_sub_goldenRatio_mul_fib (n+1)
    rw [h1, abs_pow, le_div_iff₀ hBR]
    have h2 : |ψ| = φ⁻¹ := by rw [inv_goldenRatio, abs_of_neg goldenConj_neg]
    rw [h2, inv_pow, inv_mul_le_iff₀ (by positivity [goldenRatio_pos]), mul_one]
    have h3 : φ * (Nat.fib (n+1):ℝ) + Nat.fib n = φ ^ (n+1) := goldenRatio_mul_fib_succ_add_fib n
    have : (0:ℝ) ≤ Nat.fib n := by positivity
    nlinarith [one_lt_goldenRatio]
  have hk : ∀ k ∈ range B, |(k:ℝ) * φ - (k * p : ℝ) / B| ≤ 1 / B := by
    intro k hk
    have hkB : (k:ℝ) ≤ B := by exact_mod_cast (Finset.mem_range.mp hk).le
    have : (k:ℝ) * φ - (k * p : ℝ) / B = -((k:ℝ) / B * (p - φ * B)) := by field_simp; ring
    rw [this, abs_neg, abs_mul]
    have h1 : |(k:ℝ)/B| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact (div_le_one hBR).mpr hkB
    calc _ ≤ 1 * (1/(B:ℝ)) := mul_le_mul h1 herr (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hup : ((∑ k ∈ range B, ⌊c + k * φ⌋ : ℤ):ℝ) ≤ ((∑ k ∈ range B, ⌊(c + 1/B) + (k * p : ℝ) / B⌋ : ℤ):ℝ) := by
    exact_mod_cast Finset.sum_le_sum fun k hk' => Int.floor_mono (by have := abs_le.mp (hk k hk'); push_cast; linarith)
  have hlo : ((∑ k ∈ range B, ⌊(c - 1/B) + (k * p : ℝ) / B⌋ : ℤ):ℝ) ≤ ((∑ k ∈ range B, ⌊c + k * φ⌋ : ℤ):ℝ) := by
    exact_mod_cast Finset.sum_le_sum fun k hk' => Int.floor_mono (by have := abs_le.mp (hk k hk'); push_cast; linarith)
  rw [sum_floor_kp B p hB hcop] at hup hlo
  have hs : |∑ k ∈ range B, ((k:ℝ) * φ) - ∑ k ∈ range B, ((k * p : ℝ) / B)| ≤ 1 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range B, |(k:ℝ) * φ - (k * p : ℝ) / B| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range B, 1 / (B:ℝ) := Finset.sum_le_sum hk
      _ = 1 := by simp; field_simp
  have hf : ∑ k ∈ range B, Int.fract (c + k * φ)
      = B * c + ∑ k ∈ range B, ((k:ℝ) * φ) - ((∑ k ∈ range B, ⌊c + k * φ⌋ : ℤ):ℝ) := by
    simp only [Int.fract, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    push_cast; simp
  have e1 : (B:ℝ) * (c + 1/B) = B * c + 1 := by field_simp
  have e2 : (B:ℝ) * (c - 1/B) = B * c - 1 := by field_simp
  rw [e1] at hup; rw [e2] at hlo
  have f1 := Int.floor_le ((B:ℝ) * c + 1)
  have f2 := Int.sub_one_lt_floor ((B:ℝ) * c - 1)
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  rw [hf, abs_le]
  constructor <;> linarith

/-- tetszőleges hosszra: q teljes szakasz és egy csonka -/
lemma hosszu (n N : ℕ) (c : ℝ) :
    |∑ k ∈ range N, Int.fract (c + k * φ) - (N : ℝ) / 2| ≤ 4 * N / Nat.fib (n+1) + Nat.fib (n+1) := by
  set B := Nat.fib (n+1) with hBdef
  have hB : 0 < B := Nat.fib_pos.mpr (by omega)
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  induction N using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    by_cases hN : N < B
    · have h1 : |∑ k ∈ range N, Int.fract (c + k * φ) - (N : ℝ) / 2| ≤ N := by
        have a : 0 ≤ ∑ k ∈ range N, Int.fract (c + k * φ) := Finset.sum_nonneg fun _ _ => Int.fract_nonneg _
        have b : ∑ k ∈ range N, Int.fract (c + k * φ) ≤ ∑ k ∈ range N, (1:ℝ) :=
          Finset.sum_le_sum fun _ _ => (Int.fract_lt_one _).le
        simp at b
        have : (0:ℝ) ≤ N := by positivity
        rw [abs_le]; constructor <;> linarith
      have h2 : (N:ℝ) ≤ B := by exact_mod_cast hN.le
      have h3 : (0:ℝ) ≤ 4 * N / B := by positivity
      linarith
    · push Not at hN
      obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hN
      have h1 := ih K (by omega) (c + B * φ)
      have h2 := blokk n c
      rw [← hBdef] at h2
      rw [Finset.sum_range_add]
      have h3 : ∀ x ∈ range K, Int.fract (c + ((B + x : ℕ):ℝ) * φ) = Int.fract (c + B * φ + x * φ) := by
        intro x _; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl h3]
      have h4 : 4 * ((B + K : ℕ):ℝ) / B = 4 + 4 * K / B := by push_cast; field_simp
      rw [h4]
      push_cast
      obtain ⟨a1, a2⟩ := abs_le.mp h1
      obtain ⟨b1, b2⟩ := abs_le.mp h2
      rw [abs_le]; constructor <;> linarith

/-- a törtrészek átlaga 1/2 -/
lemma atlag (c : ℝ) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, Int.fract (c + k * φ)) / N) atTop (𝓝 (1/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 8 / ε < Nat.fib (n+1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (8/ε + 1)
    refine ⟨m, lt_of_lt_of_le (b := (m:ℝ) - 1 ) (by linarith) ?_⟩
    have := Nat.le_fib_add_one (m+1)
    have h2 : m ≤ Nat.fib (m+1) + 1 := by omega
    have : (m:ℝ) ≤ Nat.fib (m+1) + 1 := by exact_mod_cast h2
    linarith
  set B := Nat.fib (n+1)
  have hBR : (0:ℝ) < B := lt_trans (by positivity) hn
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNR : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 2 * B / ε < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
  have h := hosszu n N c
  rw [Real.dist_eq, show (∑ k ∈ range N, Int.fract (c + k * φ)) / N - 1/2
    = (∑ k ∈ range N, Int.fract (c + k * φ) - (N:ℝ)/2) / N by rw [sub_div]; congr 1; field_simp, abs_div, abs_of_pos hNR,
    div_lt_iff₀ hNR]
  refine lt_of_le_of_lt h ?_
  rw [div_lt_iff₀ hε] at hn hN1
  have h1 : 4 * (N:ℝ) / B < ε / 2 * N := by
    rw [div_lt_iff₀ hBR]; nlinarith
  change 4 * (N:ℝ) / B + B < ε * N
  linarith

/-- egyenletes eloszlás: az ℓ hosszú ívbe eső tagok aránya ℓ -/
lemma iv (c l : ℝ) (h0 : 0 < l) (h1 : l ≤ 1) :
    Tendsto (fun N : ℕ => (((range N).filter (fun k : ℕ => Int.fract (c + (k:ℝ) * φ) < l)).card : ℝ) / N) atTop (𝓝 l) := by
  have key : ∀ z : ℝ, (if Int.fract z < l then (1:ℝ) else 0) = l - Int.fract z + Int.fract (z - l) := by
    intro z
    split_ifs with h
    · have : Int.fract (z - l) = Int.fract z - l + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith [Int.fract_nonneg z], by linarith, ⌊z⌋ - 1, ?_⟩
        push_cast; simp only [Int.fract]; ring
      linarith
    · push Not at h
      have : Int.fract (z - l) = Int.fract z - l := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith [Int.fract_lt_one z], ⌊z⌋, ?_⟩
        simp only [Int.fract]; ring
      linarith
  have h2 := ((atlag (c - l)).sub (atlag c)).const_add l
  rw [sub_self, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNR : (N:ℝ) ≠ 0 := by positivity
  have hs : (((range N).filter (fun k : ℕ => Int.fract (c + (k:ℝ) * φ) < l)).card : ℝ)
      = ∑ k ∈ range N, (l - Int.fract (c + (k:ℝ) * φ) + Int.fract (c + (k:ℝ) * φ - l)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← key]; split_ifs <;> simp
  rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∀ k : ℕ, c + (k:ℝ) * φ - l = c - l + k * φ := fun k => by ring
  simp only [this]
  generalize (∑ k ∈ range N, Int.fract (c - l + (k:ℝ) * φ)) = S
  generalize (∑ k ∈ range N, Int.fract (c + (k:ℝ) * φ)) = T
  field_simp; ring

/-! ## 2. A Beatty-sor maradékai -/

/-- y(x) = ⌊(x+1)φ⌋, ahol x = r − 1 -/
noncomputable def yy (x : ℕ) : ℕ := ⌊((x : ℝ) + 1) * φ⌋₊

lemma yy_also (x : ℕ) : (yy x : ℝ) ≤ ((x : ℝ) + 1) * φ :=
  Nat.floor_le (by positivity [goldenRatio_pos])
lemma yy_felso (x : ℕ) : ((x : ℝ) + 1) * φ < yy x + 1 := Nat.lt_floor_add_one _

/-- y(x) ≡ τ (mod Q) pontosan akkor, ha ((x+1)φ − τ)/Q törtrésze 1/Q-nál kisebb -/
lemma yy_mod (Q : ℕ) (hQ : 0 < Q) (τ x : ℕ) :
    yy x ≡ τ [MOD Q] ↔ Int.fract ((((x : ℝ) + 1) * φ - τ) / Q) < 1 / Q := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  have h1 := yy_also x
  have h2 := yy_felso x
  constructor
  · intro h
    have h3 : (Q : ℤ) ∣ (yy x : ℤ) - τ := (Nat.modEq_iff_dvd.mp h.symm)
    obtain ⟨n, hn⟩ := h3
    have hnR : (yy x : ℝ) - τ = Q * n := by exact_mod_cast hn
    have hfl : ⌊(((x : ℝ) + 1) * φ - τ) / Q⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hQR]; nlinarith
      · rw [div_lt_iff₀ hQR]
        have : (1:ℝ) ≤ Q := by exact_mod_cast hQ
        nlinarith
    rw [Int.fract, hfl, div_sub' hQR.ne', div_lt_div_iff_of_pos_right hQR]
    linarith
  · intro h
    set n := ⌊(((x : ℝ) + 1) * φ - τ) / Q⌋ with hn
    have h3 := Int.floor_le ((((x : ℝ) + 1) * φ - τ) / Q)
    rw [← hn, le_div_iff₀ hQR] at h3
    rw [Int.fract, ← hn, div_sub' hQR.ne', div_lt_div_iff_of_pos_right hQR] at h
    have h4 : (yy x : ℤ) = τ + Q * n := by
      have a1 : ((yy x : ℤ) : ℝ) < ((τ + Q * n + 1 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((τ + Q * n : ℤ) : ℝ) < ((yy x + 1 : ℤ) : ℝ) := by push_cast; linarith
      have b1 : (yy x : ℤ) < τ + Q * n + 1 := by exact_mod_cast a1
      have b2 : (τ + Q * n : ℤ) < yy x + 1 := by exact_mod_cast a2
      omega
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd]
    exact ⟨n, by rw [h4]; ring⟩

/-- az (x, y) pár maradékaival adott osztály -/
noncomputable def osztaly (Q ξ τ N : ℕ) : Finset ℕ :=
  (range N).filter (fun x => x ≡ ξ [MOD Q] ∧ yy x ≡ τ [MOD Q])

/-- x < N, x ≡ ξ (mod Q) ⟺ x = ξ + Qk; a darabszám a k-k darabszáma -/
lemma osztaly_card (Q ξ τ N : ℕ) (hQ : 0 < Q) (hξ : ξ < Q) :
    (osztaly Q ξ τ N).card =
      ((range ((N + (Q - 1 - ξ)) / Q)).filter
        (fun k : ℕ => Int.fract ((((ξ : ℝ) + 1) * φ - τ) / Q + (k : ℝ) * φ) < 1 / Q)).card := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  symm
  apply Finset.card_bij (fun k _ => ξ + Q * k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, osztaly] at hk ⊢
    refine ⟨?_, by simp [Nat.ModEq], ?_⟩
    · have := (Nat.le_div_iff_mul_le hQ).mp (Nat.succ_le_of_lt hk.1)
      rw [Nat.succ_mul, mul_comm] at this
      omega
    · rw [yy_mod Q hQ]
      convert hk.2 using 2
      push_cast; field_simp; ring
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hQ (by omega)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, osztaly] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    have h4 : x % Q = ξ := by rw [h2, Nat.mod_eq_of_lt hξ]
    have h5 : ξ + Q * (x / Q) = x := by rw [← h4]; exact Nat.mod_add_div x Q
    refine ⟨x / Q, ⟨?_, ?_⟩, h5⟩
    · apply Nat.lt_of_succ_le
      rw [Nat.le_div_iff_mul_le hQ, Nat.succ_mul, mul_comm]
      omega
    · rw [yy_mod Q hQ] at h3
      convert h3 using 2
      have : (x:ℝ) = ξ + Q * ((x / Q : ℕ) : ℝ) := by exact_mod_cast h5.symm
      rw [this]; field_simp; ring

/-- **Egyenletes eloszlás párokra**: minden (ξ, τ) osztály sűrűsége 1/Q² -/
theorem osztaly_suruseg (Q ξ τ : ℕ) (hQ : 0 < Q) :
    Tendsto (fun N : ℕ => ((osztaly Q ξ τ N).card : ℝ) / N) atTop (𝓝 (1 / (Q:ℝ)^2)) := by
  wlog hξ : ξ < Q generalizing ξ
  · have := this (ξ % Q) (Nat.mod_lt _ hQ)
    refine this.congr fun N => ?_
    congr 3
    unfold osztaly
    apply Finset.filter_congr
    intro x _
    simp [Nat.ModEq]
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  set K : ℕ → ℕ := fun N => (N + (Q - 1 - ξ)) / Q with hK
  have hKtop : Tendsto K atTop atTop := by
    apply (Nat.tendsto_div_const_atTop hQ.ne').comp
    exact tendsto_atTop_mono (fun N => Nat.le_add_right N _) tendsto_id
  have hlim := (iv ((((ξ : ℝ) + 1) * φ - τ) / Q) (1/Q) (by positivity)
    ((div_le_one hQR).mpr hQ1)).comp hKtop
  have hratio : Tendsto (fun N : ℕ => ((K N : ℕ):ℝ) / N) atTop (𝓝 (1/(Q:ℝ))) := by
    have hinv : Tendsto (fun N : ℕ => (1:ℝ) / N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have lo : Tendsto (fun N : ℕ => 1/(Q:ℝ) - 1 * (1 / (N:ℝ))) atTop (𝓝 (1/(Q:ℝ))) := by
      simpa using (hinv.const_mul 1).const_sub (1/(Q:ℝ))
    have hi : Tendsto (fun N : ℕ => 1/(Q:ℝ) + 1 * (1 / (N:ℝ))) atTop (𝓝 (1/(Q:ℝ))) := by
      simpa using (hinv.const_mul 1).const_add (1/(Q:ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNR : (0:ℝ) < N := by exact_mod_cast hN
      have h1 : N < Q * (K N + 1) := by
        have := Nat.lt_mul_div_succ (N + (Q - 1 - ξ)) hQ
        simp only [hK]; omega
      have h2 : (N:ℝ) < Q * (K N + 1) := by exact_mod_cast h1
      have h3 : 1/(Q:ℝ) - 1 * (1 / (N:ℝ)) = (N / Q - 1) / N := by field_simp
      rw [h3, div_le_div_iff_of_pos_right hNR, sub_le_iff_le_add, div_le_iff₀ hQR]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNR : (0:ℝ) < N := by exact_mod_cast hN
      have h1 : Q * K N ≤ N + Q := by
        have := Nat.mul_div_le (N + (Q - 1 - ξ)) Q
        simp only [hK]; omega
      have h2 : (Q:ℝ) * K N ≤ N + Q := by exact_mod_cast h1
      have h3 : 1/(Q:ℝ) + 1 * (1 / (N:ℝ)) = ((N + Q) / Q) / N := by field_simp
      rw [h3, div_le_div_iff_of_pos_right hNR, le_div_iff₀ hQR]
      linarith
  have := hlim.mul hratio
  rw [show 1/(Q:ℝ) * (1/Q) = 1/(Q:ℝ)^2 by field_simp] at this
  refine this.congr' ?_
  filter_upwards [hKtop.eventually_gt_atTop 0, eventually_gt_atTop 0] with N h1 h2
  have h1' : ((K N : ℕ):ℝ) ≠ 0 := by positivity
  rw [osztaly_card Q ξ τ N hQ hξ]
  simp only [Function.comp, hK] at h1' ⊢
  field_simp

/-! ## 3. Az egyenletes farokbecslés: d² ≤ 4N és legfeljebb 7N/d² tag -/

/-- azok az x < N, amelyekre d osztja x-et és y(x)-et is -/
noncomputable def kozos (d N : ℕ) : Finset ℕ := (range N).filter (fun x => d ∣ x ∧ d ∣ yy x)

lemma sqrt5_le : √5 ≤ 2.2361 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
lemma le_sqrt5 : 2.236 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
lemma phi_le : φ ≤ 1.61805 := by have := sqrt5_le; unfold goldenRatio; linarith
lemma le_phi : 1.618 ≤ φ := by have := le_sqrt5; unfold goldenRatio; linarith

/-- a norma: e² − eD − D² = (e − φD)(e + (φ−1)D) -/
lemma norma (e D : ℝ) : e^2 - e*D - D^2 = (e - φ*D) * (e + (φ - 1)*D) := by
  have := goldenRatio_sq; linear_combination (D^2) * this

lemma norma_nem_nulla (e D : ℤ) (hD : D ≠ 0) : e^2 - e*D - D^2 ≠ 0 := by
  intro h
  have h1 : ((e:ℝ) - φ*D) * (e + (φ - 1)*D) = 0 := by rw [← norma]; exact_mod_cast h
  have hDR : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact goldenRatio_irrational ⟨(e:ℚ)/D, by push_cast; rw [div_eq_iff hDR]; linarith⟩
  · exact goldenRatio_irrational ⟨1 - (e:ℚ)/D, by
      have : (e:ℝ)/D = 1 - φ := by rw [div_eq_iff hDR]; linarith
      push_cast; rw [this]; ring⟩

lemma norma_also (d e D : ℤ) (hD : D ≠ 0) (h1 : d ∣ e) (h2 : d ∣ D) :
    (d:ℝ)^2 ≤ |((e:ℝ) - φ*D)| * |(e + (φ - 1)*D)| := by
  have h3 : d^2 ∣ e^2 - e*D - D^2 := by
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
    exact ⟨a^2 - a*b - b^2, by ring⟩
  have h4 := Int.le_of_dvd (abs_pos.mpr (norma_nem_nulla e D hD)) ((dvd_abs _ _).mpr h3)
  have h5 : ((d^2 : ℤ):ℝ) ≤ ((|e^2 - e*D - D^2| : ℤ) : ℝ) := by exact_mod_cast h4
  push_cast at h5
  rw [norma, abs_mul] at h5
  exact h5

lemma kozos_kicsi {d x : ℕ} (hx : 0 < x) (h1 : d ∣ x) (h2 : d ∣ yy x) : d^2 ≤ 4 * (x + 1) := by
  have h := norma_also d (yy x) x (by exact_mod_cast hx.ne') (by exact_mod_cast h2) (by exact_mod_cast h1)
  have a := yy_also x; have b := yy_felso x
  have p1 := le_phi; have p2 := phi_le
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  push_cast at h
  have c1 : |(yy x:ℝ) - φ * x| ≤ φ := by rw [abs_le]; constructor <;> nlinarith
  have c2 : |(yy x:ℝ) + (φ - 1) * x| ≤ 2.2361 * x + 1.61805 := by
    rw [abs_le]; constructor <;> nlinarith
  have c3 : (d:ℝ)^2 ≤ 1.61805 * (2.2361 * x + 1.61805) :=
    h.trans (mul_le_mul (c1.trans p2) c2 (abs_nonneg _) (by norm_num))
  have : (d:ℝ)^2 ≤ 4 * (x + 1) := by nlinarith
  exact_mod_cast this

lemma kozos_ritka {d x x' : ℕ} (hd : 2 ≤ d) (hlt : x < x') (h1 : d ∣ x) (h2 : d ∣ yy x)
    (h1' : d ∣ x') (h2' : d ∣ yy x') : d^2 < 3 * (x' - x) := by
  have hD : ((x':ℤ) - x) ≠ 0 := by omega
  have h := norma_also d ((yy x':ℤ) - yy x) ((x':ℤ) - x) hD
    (dvd_sub (by exact_mod_cast h2') (by exact_mod_cast h2))
    (dvd_sub (by exact_mod_cast h1') (by exact_mod_cast h1))
  have a := yy_also x; have b := yy_felso x; have a' := yy_also x'; have b' := yy_felso x'
  have p1 := le_phi; have p2 := phi_le
  push_cast at h
  have hDR : (1:ℝ) ≤ (x':ℝ) - x := by
    have : (x:ℝ) + 1 ≤ x' := by exact_mod_cast hlt
    linarith
  set D : ℝ := (x':ℝ) - x with hDdef
  set e : ℝ := (yy x':ℝ) - yy x with hedef
  have hed : e - φ * D = (yy x' - (x'+1)*φ) - (yy x - (x+1)*φ) := by rw [hDdef, hedef]; ring
  have c1 : |e - φ * D| ≤ 1 := by rw [hed, abs_le]; constructor <;> linarith
  have c1' := abs_le.mp c1
  have c2 : |e + (φ - 1) * D| ≤ 2.2361 * D + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have c3 : (d:ℝ)^2 ≤ 1 * (2.2361 * D + 1) := h.trans (mul_le_mul c1 c2 (abs_nonneg _) zero_le_one)
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have c4 : (d:ℝ)^2 < 3 * D := by nlinarith
  have c5 : (((d^2 : ℕ)):ℝ) < ((3 * (x' - x) : ℕ):ℝ) := by
    push_cast [Nat.cast_sub hlt.le]; exact c4
  exact_mod_cast c5

/-- **Egyenletes korlát**: minden d ≥ 1, N-re legfeljebb 7N/d² ilyen x < N van -/
lemma kozos_card (d N : ℕ) (hd : 0 < d) : ((kozos d N).card : ℝ) ≤ 7 * N / (d:ℝ)^2 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · have : d = 1 := by omega
    subst this
    have : (kozos 1 N).card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    have : ((kozos 1 N).card : ℝ) ≤ N := by exact_mod_cast this
    have h0 : (0:ℝ) ≤ N := by positivity
    norm_num; linarith
  rcases (kozos d N).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he]; simp; positivity
  have hmem : ∀ x ∈ kozos d N, x < N ∧ d ∣ x ∧ d ∣ yy x := by
    intro x hx; simpa [kozos] using hx
  have hpos : ∀ x ∈ kozos d N, 0 < x := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | h
    · exfalso
      have h3 := (hmem 0 hx).2.2
      have h4 : yy 0 = 1 := by
        unfold yy
        rw [Nat.floor_eq_iff (by positivity [goldenRatio_pos])]
        have := one_lt_goldenRatio; have := goldenRatio_lt_two
        constructor <;> norm_num <;> linarith
      rw [h4] at h3
      have := Nat.le_of_dvd one_pos h3
      omega
    · exact h
  have hd4 : d^2 ≤ 4 * N := by
    obtain ⟨a, b, c⟩ := hmem x0 hx0
    have := kozos_kicsi (hpos x0 hx0) b c
    nlinarith
  have hcard : (kozos d N).card ≤ 3 * N / d^2 + 1 := by
    have hinj : Set.InjOn (fun x => 3 * x / d^2) (kozos d N : Set ℕ) := by
      have key : ∀ x ∈ kozos d N, ∀ x' ∈ kozos d N, x < x' → 3 * x / d^2 ≠ 3 * x' / d^2 := by
        intro x hx x' hx' hlt
        obtain ⟨-, b, c⟩ := hmem x hx
        obtain ⟨-, b', c'⟩ := hmem x' hx'
        have h3 := kozos_ritka h2 hlt b c b' c'
        have h4 : 3 * x / d^2 + 1 ≤ 3 * x' / d^2 := by
          rw [← Nat.add_div_right _ (by positivity)]
          exact Nat.div_le_div_right (by omega)
        omega
      intro x hx x' hx' h
      rcases lt_trichotomy x x' with h3 | h3 | h3
      · exact absurd h (key x hx x' hx' h3)
      · exact h3
      · exact absurd h.symm (key x' hx' x hx h3)
    calc _ = ((kozos d N).image (fun x => 3 * x / d^2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (3 * N / d^2 + 1)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have := (hmem x hx).1
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
      _ = _ := Finset.card_range _
  have h5 : ((kozos d N).card : ℝ) ≤ 3 * N / (d:ℝ)^2 + 1 := by
    have : ((kozos d N).card : ℝ) ≤ ((3 * N / d^2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have h6 : ((3 * N / d^2 : ℕ) : ℝ) ≤ ((3 * N : ℕ):ℝ) / ((d^2 : ℕ):ℝ) := Nat.cast_div_le
    push_cast at h6
    linarith
  have h7 : (1:ℝ) ≤ 4 * N / (d:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hd4
  calc _ ≤ 3 * N / (d:ℝ)^2 + 1 := h5
    _ ≤ 3 * N / (d:ℝ)^2 + 4 * N / (d:ℝ)^2 := by linarith
    _ = _ := by ring

/-! ## 4. Möbius-szita -/

/-- a keresett halmaz: a két kongruencia és gcd(x, y(x)) = 1 -/
noncomputable def primitivOsztaly (Q ξ τ N : ℕ) : Finset ℕ :=
  (osztaly Q ξ τ N).filter (fun x => Nat.gcd x (yy x) = 1)

lemma yy_pos (x : ℕ) : 0 < yy x := by
  have h := yy_felso x
  have : (1:ℝ) ≤ ((x:ℝ)+1) * φ := by
    have := one_lt_goldenRatio
    have hx : (0:ℝ) ≤ x := by positivity
    nlinarith
  have h2 : (0:ℝ) < yy x := by linarith
  exact_mod_cast h2

lemma yy_kicsi (x : ℕ) : yy x < 2 * x + 2 := by
  have h := yy_also x
  have := goldenRatio_lt_two
  have hx : (0:ℝ) ≤ x := by positivity
  have h2 : (yy x : ℝ) < ((2 * x + 2 : ℕ):ℝ) := by push_cast; nlinarith
  exact_mod_cast h2

open ArithmeticFunction in
lemma moebius_szum (n K : ℕ) (hn : 0 < n) (hK : n < K) :
    ∑ d ∈ range K, (if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) = if n = 1 then 1 else 0 := by
  have h1 : (range K).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hn.ne'⟩
    · rintro ⟨h, -⟩; exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hn h) hK, h⟩
  rw [← Finset.sum_filter, h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f n) coe_zeta_mul_moebius
  simp only [coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ((∑ i ∈ n.divisors, ArithmeticFunction.moebius i : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ):ℝ) := by rw [h2]
  push_cast at h3
  exact h3

/-- A_d(N): az osztály azon tagjai, ahol d | x és d | y(x) -/
noncomputable def Ad (Q ξ τ d N : ℕ) : ℕ :=
  ((osztaly Q ξ τ N).filter (fun x => d ∣ x ∧ d ∣ yy x)).card

lemma Ad_le (Q ξ τ d N : ℕ) : Ad Q ξ τ d N ≤ (kozos d N).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [osztaly, kozos, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1.1, hx.2⟩

lemma szita (Q ξ τ N : ℕ) :
    ((primitivOsztaly Q ξ τ N).card : ℝ) =
      ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * (Ad Q ξ τ d N : ℝ) := by
  set K := 2 * N + 2 with hK
  rw [tsum_eq_sum (s := range K)]
  · have h1 : ∀ x ∈ osztaly Q ξ τ N, (if Nat.gcd x (yy x) = 1 then (1:ℝ) else 0) =
        ∑ d ∈ range K, (if d ∣ x ∧ d ∣ yy x then (ArithmeticFunction.moebius d : ℝ) else 0) := by
      intro x hx
      have hxN : x < N := by
        simp only [osztaly, Finset.mem_filter, Finset.mem_range] at hx; exact hx.1
      rw [← moebius_szum (Nat.gcd x (yy x)) K (Nat.gcd_pos_of_pos_right _ (yy_pos x))
        (lt_of_le_of_lt (Nat.gcd_le_right _ (yy_pos x)) (by have := yy_kicsi x; omega))]
      simp only [Nat.dvd_gcd_iff]
    have h2 : ((primitivOsztaly Q ξ τ N).card : ℝ)
        = ∑ x ∈ osztaly Q ξ τ N, (if Nat.gcd x (yy x) = 1 then (1:ℝ) else 0) := by
      rw [primitivOsztaly, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h2, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Ad, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  · intro d hd
    have : Ad Q ξ τ d N = 0 := by
      rw [Ad, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x hx ⟨-, h2⟩
      have hxN : x < N := by
        simp only [osztaly, Finset.mem_filter, Finset.mem_range] at hx; exact hx.1
      have h3 := Nat.le_of_dvd (yy_pos x) h2
      have h4 := yy_kicsi x
      simp only [Finset.mem_range] at hd
      omega
    rw [this]; simp

/-- rögzített d-re A_d(N)/N → 1/(Qd)², ha (d, Q) = 1, különben 0 -/
lemma Ad_lim (Q ξ τ d : ℕ) (hQ : 0 < Q) (hd : 0 < d)
    (hcop : ∀ p, p.Prime → p ∣ Q → ¬ (p ∣ ξ ∧ p ∣ τ)) :
    Tendsto (fun N : ℕ => (Ad Q ξ τ d N : ℝ) / N) atTop
      (𝓝 (if Nat.Coprime d Q then 1 / ((Q:ℝ)^2 * (d:ℝ)^2) else 0)) := by
  split_ifs with h
  · obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder h.symm ξ 0
    obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder h.symm τ 0
    have h1 := osztaly_suruseg (Q * d) a b (by positivity)
    rw [show ((Q * d : ℕ):ℝ)^2 = (Q:ℝ)^2 * (d:ℝ)^2 by push_cast; ring] at h1
    refine h1.congr fun N => ?_
    congr 2
    rw [Ad]
    congr 1
    ext x
    simp only [osztaly, Finset.mem_filter, ← Nat.modEq_and_modEq_iff_modEq_mul h.symm]
    have e1 : ∀ z c : ℕ, c ≡ 0 [MOD d] → (z ≡ c [MOD d] ↔ d ∣ z) := fun z c hc =>
      ⟨fun hz => (Nat.modEq_zero_iff_dvd).mp (hz.trans hc),
       fun hz => ((Nat.modEq_zero_iff_dvd).mpr hz).trans hc.symm⟩
    have e2 : ∀ z c w : ℕ, c ≡ w [MOD Q] → (z ≡ c [MOD Q] ↔ z ≡ w [MOD Q]) := fun z c w hc =>
      ⟨fun hz => hz.trans hc, fun hz => hz.trans hc.symm⟩
    rw [e1 x a ha2, e1 (yy x) b hb2, e2 x a ξ ha1, e2 (yy x) b τ hb1]
    tauto
  · have h0 : ∀ N, Ad Q ξ τ d N = 0 := by
      intro N
      obtain ⟨p, hp, hpd, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      rw [Ad, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x hx ⟨h1, h2⟩
      simp only [osztaly, Finset.mem_filter] at hx
      refine hcop p hp hpQ ⟨?_, ?_⟩
      · exact ((hx.2.1.of_dvd hpQ).dvd_iff dvd_rfl).mp (hpd.trans h1)
      · exact ((hx.2.2.of_dvd hpQ).dvd_iff dvd_rfl).mp (hpd.trans h2)
    simp [h0]

/-- a sűrűség mint Möbius-sor -/
noncomputable def delta (Q : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) *
    (if Nat.Coprime d Q then 1 / ((Q:ℝ)^2 * (d:ℝ)^2) else 0)

/-- **Általános sűrűségtétel** (Tannery tételével, a 7/d² egyenletes korláttal). -/
theorem primitiv_suruseg (Q ξ τ : ℕ) (hQ : 0 < Q)
    (hcop : ∀ p, p.Prime → p ∣ Q → ¬ (p ∣ ξ ∧ p ∣ τ)) :
    Tendsto (fun N : ℕ => ((primitivOsztaly Q ξ τ N).card : ℝ) / N) atTop (𝓝 (delta Q)) := by
  have hsum : Summable (fun d : ℕ => 7 * (1 / (d:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 7
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (N d : ℕ) => (ArithmeticFunction.moebius d : ℝ) * ((Ad Q ξ τ d N : ℝ) / N))
    (g := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) *
      (if Nat.Coprime d Q then 1 / ((Q:ℝ)^2 * (d:ℝ)^2) else 0)) hsum ?_ ?_
  · refine h.congr fun N => ?_
    rw [szita, ← tsum_div_const]
    exact tsum_congr fun d => by ring
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (Ad_lim Q ξ τ d hQ hd hcop).const_mul _
  · filter_upwards [eventually_gt_atTop 0] with N hN d
    have hNR : (0:ℝ) < N := by exact_mod_cast hN
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hdR : (0:ℝ) < d := by exact_mod_cast hd
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hA : (Ad Q ξ τ d N : ℝ) / N ≤ 7 * (1 / (d:ℝ)^2) := by
      have h1 : (Ad Q ξ τ d N : ℝ) ≤ 7 * N / (d:ℝ)^2 :=
        le_trans (by exact_mod_cast Ad_le Q ξ τ d N) (kozos_card d N hd)
      rw [div_le_iff₀ hNR]
      calc _ ≤ _ := h1
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := (Ad Q ξ τ d N : ℝ) / N) (by positivity)]
    calc _ ≤ 1 * ((Ad Q ξ τ d N : ℝ) / N) := mul_le_mul_of_nonneg_right hmu (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hA

/-! ## 5. A sűrűség értéke -/

/-- δ(Q) = Q⁻² · ∏_{p ∤ Q} (1 − p⁻²) -/
theorem delta_szorzat (Q : ℕ) :
    HasProd (fun p : Nat.Primes => if (p:ℕ) ∣ Q then (1:ℝ) else 1 - 1 / (p:ℝ)^2) ((Q:ℝ)^2 * delta Q) ∨ Q = 0 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · exact Or.inr hQ
  left
  have hQR : (Q:ℝ) ≠ 0 := by positivity
  set f : ℕ → ℝ := fun d => if Nat.Coprime d Q then (ArithmeticFunction.moebius d : ℝ) / (d:ℝ)^2 else 0 with hf
  have h1 : (Q:ℝ)^2 * delta Q = ∑' d, f d := by
    rw [delta, ← tsum_mul_left]
    refine tsum_congr fun d => ?_
    simp only [hf]
    split_ifs
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have : (d:ℝ) ≠ 0 := by positivity
        field_simp
    · simp
  rw [h1]
  have hf1 : f 1 = 1 := by simp [hf]
  have hf0 : f 0 = 0 := by simp [hf]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [hf, Nat.coprime_mul_iff_left]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
    by_cases hm : Nat.Coprime m Q <;> by_cases hn : Nat.Coprime n Q
    · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn]
      push_cast; rw [div_mul_div_comm, mul_pow]
    · rw [ite_eq_right (fun h => hn h.2), ite_eq_right hn, mul_zero]
    · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, zero_mul]
    · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, zero_mul]
  have hsum : Summable (fun n => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    simp only [hf, Real.norm_eq_abs]
    split_ifs
    · rw [abs_div, abs_of_nonneg (a := (d:ℝ)^2) (by positivity)]
      exact div_le_div_of_nonneg_right hmu (by positivity)
    · simp
  have h2 := EulerProduct.eulerProduct_hasProd hf1 hmul hsum hf0
  convert h2 using 2 with p
  have hp := p.2
  split_ifs with hpQ
  · rw [tsum_eq_single 0]
    · simp [hf1]
    · intro e he
      have : ¬ Nat.Coprime ((p:ℕ)^e) Q := by
        rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero he), Nat.Prime.coprime_iff_not_dvd hp]
        simpa using hpQ
      simp only [hf, ite_eq_right this]
  · have hcp : Nat.Coprime (p:ℕ) Q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpQ
    rw [tsum_eq_sum (s := {0, 1})]
    · rw [Finset.sum_pair (by norm_num)]
      simp only [pow_zero, pow_one, hf1]
      simp only [hf, ite_eq_left hcp, ArithmeticFunction.moebius_apply_prime hp]
      push_cast; ring
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      have : ArithmeticFunction.moebius ((p:ℕ)^e) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp he.1, ite_eq_right he.2]
      simp [hf, this]

lemma delta_egy : delta 1 = 6 / π^2 := by
  have h1 : (1:ℝ) < (2:ℂ).re := by norm_num
  have h2 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h1, riemannZeta_two] at h2
  have h3 : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 = ((delta 1 : ℝ) : ℂ) := by
    rw [LSeries, delta, Complex.ofReal_tsum]
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [LSeries.term_of_ne_zero hd.ne']
      simp [div_eq_mul_inv]
  rw [h3] at h2
  have h4 : π^2 / 6 * delta 1 = 1 := by exact_mod_cast h2
  have := Real.pi_pos
  field_simp at h4 ⊢
  linarith

/-- zárt alak: δ(Q) = (6/π²) / (Q² · ∏_{p | Q} (1 − p⁻²)) -/
theorem delta_zart (Q : ℕ) (hQ : 0 < Q) :
    (Q:ℝ)^2 * delta Q * ∏ p ∈ Q.primeFactors, (1 - 1 / (p:ℝ)^2) = 6 / π^2 := by
  have h1 := (delta_szorzat Q).resolve_right hQ.ne'
  have h2 := (delta_szorzat 1).resolve_right one_ne_zero
  rw [Nat.cast_one, one_pow, one_mul, delta_egy] at h2
  have h3 : HasProd (fun p : Nat.Primes => if (p:ℕ) ∣ Q then 1 - 1 / (p:ℝ)^2 else 1)
      (∏ p ∈ Q.primeFactors, (1 - 1 / (p:ℝ)^2)) := by
    have h4 : HasProd (fun p : Nat.Primes => if (p:ℕ) ∣ Q then 1 - 1 / (p:ℝ)^2 else 1)
      (∏ p ∈ Q.primeFactors.subtype Nat.Prime, if (p:ℕ) ∣ Q then 1 - 1 / (p:ℝ)^2 else 1) := by
      apply hasProd_prod_of_ne_finset_one
      intro p hp
      rw [ite_eq_right]
      intro hd
      exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, hQ.ne'⟩))
    convert h4 using 1
    rw [Finset.prod_subtype_eq_prod_filter (f := fun p : ℕ => if p ∣ Q then 1 - 1 / (p:ℝ)^2 else 1)]
    rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    exact Finset.prod_congr rfl fun p hp => by rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
  refine (h1.mul h3).unique ?_
  convert h2 using 2 with p
  have : ¬ (p:ℕ) ∣ 1 := by have := p.2.one_lt; intro h; have := Nat.le_of_dvd one_pos h; omega
  rw [ite_eq_right this]
  split_ifs <;> simp

/-! ## 6. Egységszorzók -/

/-- az egységszorzós család: (x, y) ≡ u·(ξ, τ) (mod Q) valamely Q-hoz relatív prím u-val -/
noncomputable def egysegCsalad (Q ξ τ N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun x => (∃ u, Nat.Coprime u Q ∧ x ≡ u * ξ [MOD Q] ∧ yy x ≡ u * τ [MOD Q]) ∧
    Nat.gcd x (yy x) = 1)

/-- különböző u-k különböző osztályt adnak -/
lemma u_egyertelmu (Q ξ τ u v : ℕ)
    (hcop : ∀ p, p.Prime → p ∣ Q → ¬ (p ∣ ξ ∧ p ∣ τ))
    (h1 : u * ξ ≡ v * ξ [MOD Q]) (h2 : u * τ ≡ v * τ [MOD Q]) : u ≡ v [MOD Q] := by
  have hg : IsCoprime (Q:ℤ) ((Nat.gcd ξ τ : ℕ):ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    by_contra hc
    obtain ⟨p, hp, hpQ, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hcop p hp hpQ (Nat.dvd_gcd_iff.mp hpg)
  have d1 := (Nat.modEq_iff_dvd.mp h1)
  have d2 := (Nat.modEq_iff_dvd.mp h2)
  push_cast at d1 d2
  rw [← sub_mul] at d1 d2
  have d3 : (Q:ℤ) ∣ ((v:ℤ) - u) * ((Nat.gcd ξ τ : ℕ):ℤ) := by
    rw [Nat.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (d1.mul_right _) (d2.mul_right _)
  exact Nat.modEq_iff_dvd.mpr (hg.dvd_of_dvd_mul_right d3)

/-- **Az egységszorzós család sűrűsége φ(Q)·δ(Q)** -/
theorem egyseg_suruseg (Q ξ τ : ℕ) (hQ : 0 < Q)
    (hcop : ∀ p, p.Prime → p ∣ Q → ¬ (p ∣ ξ ∧ p ∣ τ)) :
    Tendsto (fun N : ℕ => ((egysegCsalad Q ξ τ N).card : ℝ) / N) atTop
      (𝓝 (Nat.totient Q * delta Q)) := by
  classical
  set U := (range Q).filter (fun u => Nat.Coprime Q u) with hU
  have h1 : ∀ N, egysegCsalad Q ξ τ N = U.biUnion (fun u => primitivOsztaly Q (u*ξ) (u*τ) N) := by
    intro N
    ext x
    simp only [egysegCsalad, primitivOsztaly, osztaly, hU, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨hx, ⟨u, hu, a, b⟩, hg⟩
      refine ⟨u % Q, ⟨Nat.mod_lt _ hQ, ?_⟩, ⟨hx, ?_, ?_⟩, hg⟩
      · rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
        exact hu.symm
      · exact a.trans ((Nat.mod_modEq u Q).symm.mul_right ξ)
      · exact b.trans ((Nat.mod_modEq u Q).symm.mul_right τ)
    · rintro ⟨u, ⟨-, hu⟩, ⟨hx, a, b⟩, hg⟩
      exact ⟨hx, ⟨u, hu.symm, a, b⟩, hg⟩
  have h2 : ∀ N, ((egysegCsalad Q ξ τ N).card : ℝ) / N
      = ∑ u ∈ U, ((primitivOsztaly Q (u*ξ) (u*τ) N).card : ℝ) / N := by
    intro N
    rw [h1, Finset.card_biUnion, Nat.cast_sum, Finset.sum_div]
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [primitivOsztaly, osztaly, Finset.mem_filter] at hx hx'
    simp only [hU, Finset.mem_range, Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    apply huv
    have := u_egyertelmu Q ξ τ u v hcop (hx.1.2.1.symm.trans hx'.1.2.1) (hx.1.2.2.symm.trans hx'.1.2.2)
    exact Nat.ModEq.eq_of_lt_of_lt this hu.1 hv.1
  have h3 : Tendsto (fun N : ℕ => ∑ u ∈ U, ((primitivOsztaly Q (u*ξ) (u*τ) N).card : ℝ) / N) atTop
      (𝓝 (∑ _u ∈ U, delta Q)) := by
    refine tendsto_finsetSum _ fun u hu => primitiv_suruseg Q _ _ hQ ?_
    intro p hp hpQ ⟨a, b⟩
    simp only [hU, Finset.mem_filter] at hu
    have hpu : ¬ p ∣ u := fun h =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpQ, h⟩) hu.2
    exact hcop p hp hpQ ⟨(hp.dvd_mul.mp a).resolve_left hpu, (hp.dvd_mul.mp b).resolve_left hpu⟩
  rw [Finset.sum_const, nsmul_eq_mul, hU, ← Nat.totient_eq_card_coprime] at h3
  exact h3.congr fun N => (h2 N).symm

/-! ## 7. A cikk 2. tétele: a konkrét M, r₀, t₀ -/

/-- ⌊rφ⌋ valós számmal ugyanaz, mint a PrimmentesSugar.lean egész négyzetgyökös t-je -/
theorem t_eq (r : ℕ) : _root_.t r = ⌊(r:ℝ) * φ⌋₊ := by
  have h1 : (r:ℝ) * φ = ((r:ℝ) + √((5 * r^2 : ℕ):ℝ)) / (2:ℕ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    unfold goldenRatio; ring
  rw [h1, Nat.floor_div_natCast, add_comm, Nat.floor_add_natCast (Real.sqrt_nonneg _),
    Real.nat_floor_real_sqrt_eq_nat_sqrt, _root_.t, add_comm]

lemma yy_t (x : ℕ) : yy x = _root_.t (x + 1) := by
  rw [t_eq, yy]; push_cast; rfl

lemma M_pos : 0 < M := by norm_num [M]

/-- a kezdőosztály nem osztható közös fedőprímmel -/
lemma M_cop : ∀ p, p.Prime → p ∣ M → ¬ (p ∣ (r0 - 1) ∧ p ∣ t0) := by
  intro p hp hpM ⟨h1, h2⟩
  have h3 : p ∣ Nat.gcd M (Nat.gcd (r0 - 1) t0) := Nat.dvd_gcd hpM (Nat.dvd_gcd h1 h2)
  have h4 : Nat.gcd M (Nat.gcd (r0 - 1) t0) = 1 := by norm_num [M, r0, t0]
  rw [h4] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- δ_M = M⁻² · ∏_{p ∤ M} (1 − p⁻²), ahogy a cikkben -/
noncomputable def deltaM : ℝ :=
  1 / (M:ℝ)^2 * ∏' p : Nat.Primes, (if (p:ℕ) ∣ M then (1:ℝ) else 1 - 1 / (p:ℝ)^2)

lemma deltaM_eq : deltaM = delta M := by
  have h := ((delta_szorzat M).resolve_right M_pos.ne').tprod_eq
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast M_pos.ne'
  rw [deltaM, h]; field_simp

/-- r ↔ x = r − 1 átszámozás -/
lemma atszamoz (N : ℕ) (P : ℕ → Prop) [DecidablePred P] [DecidablePred fun x => P (x+1)] :
    ((Icc 1 N).filter P).card = ((range N).filter (fun x => P (x+1))).card := by
  symm
  apply Finset.card_bij (fun x _ => x + 1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · intro a _ b _ h; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr ⊢
    exact ⟨r - 1, ⟨by omega, by rw [Nat.sub_add_cancel hr.1.1]; exact hr.2⟩, by omega⟩

lemma modEq_pred (x c : ℕ) (hc : 1 ≤ c) : x + 1 ≡ c [MOD M] ↔ x ≡ c - 1 [MOD M] := by
  constructor
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel hc]
  · intro h
    have := h.add_right 1
    rwa [Nat.sub_add_cancel hc] at this

open Classical in
/-- **2. TÉTEL (b).** Az összes pozitív sorindex között azoknak az r-eknek, amelyekre r ≡ r₀,
⌊rφ⌋ ≡ t₀ (mod M), és a sor primitív (gcd(r−1, ⌊rφ⌋) = 1), a természetes sűrűsége pontosan δ_M. -/
theorem tetel_2b :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun r : ℕ => r ≡ r0 [MOD M] ∧
      ⌊(r:ℝ) * φ⌋₊ ≡ t0 [MOD M] ∧ Nat.gcd (r - 1) ⌊(r:ℝ) * φ⌋₊ = 1)).card : ℝ) / N)
      atTop (𝓝 deltaM) := by
  rw [deltaM_eq]
  refine (primitiv_suruseg M (r0 - 1) t0 M_pos M_cop).congr fun N => ?_
  congr 2
  rw [atszamoz]
  congr 1
  ext x
  simp only [primitivOsztaly, osztaly, Finset.mem_filter, ← t_eq, yy_t,
    modEq_pred x r0 (by norm_num [r0]), Nat.add_sub_cancel]
  tauto

open Classical in
/-- **2. TÉTEL (b), a relatív arány.** A két kongruenciának eleget tevő sorok között a primitívek
aránya ∏_{p ∤ M} (1 − p⁻²). -/
theorem tetel_2b_arany :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun r : ℕ => r ≡ r0 [MOD M] ∧ ⌊(r:ℝ) * φ⌋₊ ≡ t0 [MOD M] ∧
        Nat.gcd (r - 1) ⌊(r:ℝ) * φ⌋₊ = 1)).card : ℝ) /
      (((Icc 1 N).filter (fun r : ℕ => r ≡ r0 [MOD M] ∧ ⌊(r:ℝ) * φ⌋₊ ≡ t0 [MOD M])).card : ℝ))
      atTop (𝓝 (∏' p : Nat.Primes, (if (p:ℕ) ∣ M then (1:ℝ) else 1 - 1 / (p:ℝ)^2))) := by
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast M_pos.ne'
  have h1 : Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun r : ℕ => r ≡ r0 [MOD M] ∧
      ⌊(r:ℝ) * φ⌋₊ ≡ t0 [MOD M])).card : ℝ) / N) atTop (𝓝 (1 / (M:ℝ)^2)) := by
    refine (osztaly_suruseg M (r0 - 1) t0 M_pos).congr fun N => ?_
    congr 2
    rw [atszamoz]
    congr 1
    ext x
    simp only [osztaly, Finset.mem_filter, ← t_eq, yy_t, modEq_pred x r0 (by norm_num [r0])]
  have h2 := tetel_2b.div h1 (by positivity)
  have h3 : deltaM / (1 / (M:ℝ)^2)
      = ∏' p : Nat.Primes, (if (p:ℕ) ∣ M then (1:ℝ) else 1 - 1 / (p:ℝ)^2) := by
    rw [deltaM]; field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNR : (N:ℝ) ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hNR _ _

/-- az u-hoz tartozó osztály: a sor első két tagja ≡ u·(a, b) (mod M) -/
def UOsztaly (u r : ℕ) : Prop :=
  ⌊(r:ℝ) * φ⌋₊ + r - 1 ≡ u * va [MOD M] ∧ 2 * ⌊(r:ℝ) * φ⌋₊ + r - 1 ≡ u * vb [MOD M]

/-- a sor első két tagjának feltétele ugyanaz, mint az (r−1, ⌊rφ⌋) párra írt feltétel -/
lemma u_atiras (u x y : ℕ) :
    (y + (x + 1) - 1 ≡ u * va [MOD M] ∧ 2 * y + (x + 1) - 1 ≡ u * vb [MOD M]) ↔
    (x ≡ u * (r0 - 1) [MOD M] ∧ y ≡ u * t0 [MOD M]) := by
  have e1 : (r0 - 1) + t0 = va + M * 1 := by norm_num [r0, t0, va, M]
  have e2 : 2 * t0 + (r0 - 1) = vb + M * 2 := by norm_num [r0, t0, vb, M]
  have c1 : u * va ≡ u * (r0 - 1) + u * t0 [MOD M] := by
    rw [← mul_add, e1]; apply Nat.ModEq.mul_left; simp [Nat.ModEq]
  have c2 : u * vb ≡ 2 * (u * t0) + u * (r0 - 1) [MOD M] := by
    rw [show 2 * (u * t0) + u * (r0 - 1) = u * (2 * t0 + (r0 - 1)) by ring, e2]
    apply Nat.ModEq.mul_left; simp [Nat.ModEq]
  rw [show y + (x + 1) - 1 = x + y by omega, show 2 * y + (x + 1) - 1 = y + (x + y) by omega]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h1.trans c1
    have h4 := h2.trans c2
    rw [show 2 * (u * t0) + u * (r0 - 1) = u * t0 + (u * (r0 - 1) + u * t0) by ring] at h4
    have h5 : y ≡ u * t0 [MOD M] := Nat.ModEq.add_right_cancel h3 h4
    exact ⟨Nat.ModEq.add_right_cancel h5 h3, h5⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(h1.add h2).trans c1.symm, ?_⟩
    have := h2.add (h1.add h2)
    rw [show u * t0 + (u * (r0 - 1) + u * t0) = 2 * (u * t0) + u * (r0 - 1) by ring] at this
    exact this.trans c2.symm

open Classical in
/-- **2. TÉTEL (c), a sűrűség.** Az M-hez relatív prím u szorzókkal kapott osztályok egyesítésében
a primitív sorok természetes sűrűsége pontosan φ(M)·δ_M. -/
theorem tetel_2c :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun r : ℕ => (∃ u, Nat.Coprime u M ∧ UOsztaly u r) ∧
      Nat.gcd (r - 1) ⌊(r:ℝ) * φ⌋₊ = 1)).card : ℝ) / N)
      atTop (𝓝 (Nat.totient M * deltaM)) := by
  rw [deltaM_eq]
  refine (egyseg_suruseg M (r0 - 1) t0 M_pos M_cop).congr fun N => ?_
  congr 2
  rw [atszamoz]
  congr 1
  ext x
  simp only [egysegCsalad, Finset.mem_filter, UOsztaly, ← t_eq, yy_t, u_atiras, Nat.add_sub_cancel]

/-- **2. TÉTEL (c), prímmentesség.** E család minden r > 2521 indexű sorában minden tag összetett. -/
theorem tetel_2c_primmentes (u r : ℕ) (hu : UOsztaly u r) (hr : 2521 < r) (k : ℕ) :
    ¬ (sor (⌊(r:ℝ) * φ⌋₊ + r - 1) (2 * ⌊(r:ℝ) * φ⌋₊ + r - 1) k).Prime := by
  have htr : r ≤ ⌊(r:ℝ) * φ⌋₊ := by
    apply Nat.le_floor
    have := one_lt_goldenRatio
    have hr0 : (0:ℝ) ≤ r := by positivity
    nlinarith
  obtain ⟨h1, h2⟩ := hu
  set a' := ⌊(r:ℝ) * φ⌋₊ + r - 1 with ha
  set b' := 2 * ⌊(r:ℝ) * φ⌋₊ + r - 1 with hb
  have ha2 : 2521 < a' := by omega
  have hb2 : 2521 < b' := by omega
  have hszor : ∀ n, sor (u * va) (u * vb) n = u * sor va vb n ∧
      sor (u * va) (u * vb) (n+1) = u * sor va vb (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => exact ⟨ih.2, by rw [sor_add_two, sor_add_two, ih.1, ih.2]; ring⟩
  obtain ⟨p, hp2, hp, hM, hd⟩ : ∃ p, 2 ≤ p ∧ p ≤ 2521 ∧ p ∣ M ∧ p ∣ sor va vb k := by
    obtain ⟨h, hh, hn⟩ := lefedes (k % 720) (Nat.mod_lt _ (by norm_num))
    obtain ⟨hM, hm1, hrm, h720, hF, hr', hp2, hp⟩ := harmasok_jo h hh
    refine ⟨h.1, hp2, hp, hM, ?_⟩
    have hnm : k % h.2.1 = h.2.2 := by rw [← hn, Nat.mod_mod_of_dvd k h720]
    have := oszt_periodikus va vb h.1 h.2.1 h.2.2 hm1 hF hr' (k / h.2.1)
    rwa [show h.2.2 + k / h.2.1 * h.2.1 = k by rw [← hnm]; exact Nat.mod_add_div' k _] at this
  have hd' : p ∣ sor a' b' k := by
    have h3 := (sor_modEq p a' b' (u * va) (u * vb) (h1.of_dvd hM) (h2.of_dvd hM) k).1
    rw [(hszor k).1] at h3
    exact (h3.dvd_iff dvd_rfl).mpr (hd.mul_left u)
  intro hq
  have hge := (sor_also a' b' k).1
  rcases hq.eq_one_or_self_of_dvd p hd' with h | h
  · omega
  · have : min a' b' ≤ 2521 := by omega
    omega

/-- **2. TÉTEL (c), az osztályok diszjunktak**: ugyanaz a sor csak egyetlen u (mod M) osztályába eshet.
Az M-hez relatív prím maradékok száma φ(M), ennyi osztály van. -/
theorem tetel_2c_diszjunkt (u v r : ℕ) (hr : 1 ≤ r) (hu : UOsztaly u r) (hv : UOsztaly v r) :
    u ≡ v [MOD M] := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 1 := ⟨r - 1, by omega⟩
  have a := (u_atiras u x _).mp hu
  have b := (u_atiras v x _).mp hv
  exact u_egyertelmu M (r0 - 1) t0 u v M_cop (a.1.symm.trans b.1) (a.2.symm.trans b.2)

/-- minden u-hoz végtelen sok, sőt pozitív sűrűségű sor tartozik: egy-egy osztály sűrűsége is δ_M -/
theorem tetel_2c_egy_osztaly (u : ℕ) (hu : Nat.Coprime u M) :
    Tendsto (fun N : ℕ => ((primitivOsztaly M (u * (r0 - 1)) (u * t0) N).card : ℝ) / N)
      atTop (𝓝 deltaM) := by
  rw [deltaM_eq]
  refine primitiv_suruseg M _ _ M_pos ?_
  intro p hp hpQ ⟨a, b⟩
  have hpu : ¬ p ∣ u := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, hpQ⟩) hu
  exact M_cop p hp hpQ ⟨(hp.dvd_mul.mp a).resolve_left hpu, (hp.dvd_mul.mp b).resolve_left hpu⟩

/-! ## 8. Számértékek -/

lemma M_primek : M.primeFactors =
    {2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 541, 1103, 2521} := by
  have h : M = ∏ p ∈ ({2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 541, 1103, 2521} : Finset ℕ), p := by
    decide +kernel
  rw [h]
  apply Nat.primeFactors_prod
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

/-- φ(M) = 288204660589021102080000000 -/
theorem fiM : Nat.totient M = 288204660589021102080000000 := by
  have h := Nat.totient_mul_prod_primeFactors M
  rw [M_primek] at h
  have h1 : ∏ p ∈ ({2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 541, 1103, 2521} : Finset ℕ), p = M := by
    decide +kernel
  have h2 : ∏ p ∈ ({2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 541, 1103, 2521} : Finset ℕ), (p - 1)
      = 288204660589021102080000000 := by decide +kernel
  rw [h1, h2, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left M_pos h

lemma deltaM_zart : deltaM = 6 / π^2 / ((M:ℝ)^2 *
    ∏ p ∈ ({2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 541, 1103, 2521} : Finset ℕ), (1 - 1 / (p:ℝ)^2)) := by
  have h := delta_zart M M_pos
  rw [M_primek] at h
  rw [deltaM_eq, ← h]
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast M_pos.ne'
  have hP : ∏ p ∈ ({2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 541, 1103, 2521} : Finset ℕ), (1 - 1 / (p:ℝ)^2) ≠ 0 := by
    norm_num
  field_simp

lemma hat_per_pi : 0.60792 < 6 / π^2 ∧ 6 / π^2 < 0.60793 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- δ_M ≈ 2,977 · 10⁻⁵⁵ -/
theorem deltaM_ertek : 2.9765e-55 < deltaM ∧ deltaM < 2.9775e-55 := by
  obtain ⟨h1, h2⟩ := hat_per_pi
  rw [deltaM_zart]
  generalize 6 / π^2 = c at h1 h2 ⊢
  norm_num [M]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num at h1 ⊢; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith

theorem deltaM_pos : 0 < deltaM := lt_trans (by norm_num) deltaM_ertek.1

/-- φ(M)·δ_M ≈ 8,580 · 10⁻²⁹ -/
theorem csaladsuruseg_ertek : 8.5795e-29 < Nat.totient M * deltaM ∧ Nat.totient M * deltaM < 8.5805e-29 := by
  obtain ⟨h1, h2⟩ := hat_per_pi
  rw [deltaM_zart, fiM]
  generalize 6 / π^2 = c at h1 h2 ⊢
  norm_num [M]
  rw [← mul_div_assoc]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num at h1 ⊢; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith

end WythoffSuruseg

#print axioms WythoffSuruseg.tetel_2b
#print axioms WythoffSuruseg.tetel_2b_arany
#print axioms WythoffSuruseg.tetel_2c
#print axioms WythoffSuruseg.tetel_2c_primmentes
#print axioms WythoffSuruseg.tetel_2c_diszjunkt
#print axioms WythoffSuruseg.csaladsuruseg_ertek
