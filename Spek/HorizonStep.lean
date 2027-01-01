import Mathlib

/-!
# One step across the horizon
Kruskal product of a Schwarzschild black hole: `U V = (1 - ρ) e^ρ`, `ρ = r / 2M`.
A two-term rule `x (n+1) = a x n + b x (n-1)` with real characteristic roots `l, m`
acts on null coordinates by `(U, V) ↦ (m U, l V)`.
-/

open Real

namespace HorizonStep

/-- The Kruskal product as a function of `ρ = r / 2M`. -/
noncomputable def h (ρ : ℝ) : ℝ := (1 - ρ) * exp ρ

theorem h_zero : h 0 = 1 := by simp [h]
theorem h_one : h 1 = 0 := by simp [h]

theorem h_deriv (x : ℝ) : HasDerivAt h (-x * exp x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 := h1.mul (Real.hasDerivAt_exp x)
  exact h2.congr_deriv (by ring)

theorem h_strictAnti : StrictAntiOn h (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact fun x _ => (h_deriv x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(h_deriv x).deriv]
    nlinarith [mul_pos hx (exp_pos x)]

/-- `U V = 1` is the singularity and nothing else. -/
theorem singularity_iff {ρ : ℝ} (hρ : 0 ≤ ρ) : h ρ = 1 ↔ ρ = 0 := by
  constructor
  · intro e
    exact h_strictAnti.injOn hρ (Set.mem_Ici.2 le_rfl) (by rw [e, h_zero])
  · rintro rfl; exact h_zero

/-- `U V = -1` is exactly one radius, and it lies outside the horizon. -/
theorem mirror_exists_unique : ∃! ρ : ℝ, 0 ≤ ρ ∧ h ρ = -1 := by
  have hc : ContinuousOn h (Set.Icc 1 2) :=
    fun x _ => (h_deriv x).continuousAt.continuousWithinAt
  have h2 : h 2 ≤ -1 := by
    have : (1:ℝ) ≤ exp 2 := Real.one_le_exp (by norm_num)
    unfold h; nlinarith
  have := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) hc
  obtain ⟨ρ, hρ, e⟩ := this ⟨h2, by rw [h_one]; norm_num⟩
  refine ⟨ρ, ⟨by linarith [hρ.1], e⟩, ?_⟩
  rintro y ⟨hy, ey⟩
  exact h_strictAnti.injOn hy (Set.mem_Ici.2 (by linarith [hρ.1])) (by rw [ey, e])

theorem mirror_outside {ρ : ℝ} (_hρ : 0 ≤ ρ) (e : h ρ = -1) : 1 < ρ := by
  by_contra hn
  push Not at hn
  have : 0 ≤ h ρ := mul_nonneg (by linarith) (exp_pos ρ).le
  linarith

/-- The radius does not depend on the units of `U` and `V`: if the singularity is
    `U V = s`, its mirror `U V = -s` is the same radius for every `s > 0`. -/
theorem mirror_unit_free {s ρ : ℝ} (hs : 0 < s) : s * h ρ = -s ↔ h ρ = -1 := by
  constructor
  · intro e
    have : s * (h ρ + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hs.ne'
    · linarith
  · intro e; rw [e]; ring

/-- Real characteristic roots of the rule `(a, b)`. -/
def Roots (a b l m : ℝ) : Prop := l + m = a ∧ l * m = -b

/-- One step multiplies the Kruskal product by `-b`. -/
theorem step_product {a b l m : ℝ} (r : Roots a b l m) (U V : ℝ) :
    (m * U) * (l * V) = -b * (U * V) := by
  have := r.2
  calc (m * U) * (l * V) = (l * m) * (U * V) := by ring
    _ = -b * (U * V) := by rw [this]

/-- Subtractive rules (`b = -1`) have no real null directions. -/
theorem no_real_roots {a l m : ℝ} (ha : a = -1 ∨ a = 0 ∨ a = 1) : ¬ Roots a (-1) l m := by
  rintro ⟨h1, h2⟩
  have h3 : a ^ 2 - 4 = (l - m) ^ 2 := by rw [← h1]; nlinarith
  rcases ha with rfl | rfl | rfl <;> nlinarith [sq_nonneg (l - m)]

/-- Rules with `b = 0` fall onto the horizon in one step. -/
theorem falls_on_horizon {a l m : ℝ} (r : Roots a 0 l m) (U V : ℝ) :
    (m * U) * (l * V) = 0 := by
  rw [step_product r]; ring

/-- **Theorem 1.** A minimal rule exchanges the singularity with its mirror iff `b = 1`. -/
theorem swaps_iff {a b : ℝ} (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (_ha : a = -1 ∨ a = 0 ∨ a = 1) :
    (∃ l m, Roots a b l m ∧ ∀ U V : ℝ, (m * U) * (l * V) = -(U * V)) ↔ b = 1 := by
  constructor
  · rintro ⟨l, m, r, H⟩
    have := H 1 1
    rw [step_product r] at this
    linarith
  · rintro rfl
    have hd : (0:ℝ) ≤ a ^ 2 + 4 := by positivity
    have hs := Real.sq_sqrt hd
    refine ⟨(a + √(a ^ 2 + 4)) / 2, (a - √(a ^ 2 + 4)) / 2, ⟨by ring, by nlinarith⟩, ?_⟩
    intro U V
    nlinarith [congrArg (fun t => t * (U * V)) hs]

/-- **Theorem 2.** Among the crossing rules only `a = 0` ever returns; the two others,
    `a = 1` and `a = -1`, never do. -/
theorem returns_iff {a l m : ℝ} (r : Roots a 1 l m) :
    (∃ n : ℕ, 0 < n ∧ l ^ n = 1 ∧ m ^ n = 1) ↔ a = 0 := by
  obtain ⟨h1, h2⟩ := r
  constructor
  · rintro ⟨n, hn, hl, hm⟩
    have key : ∀ x : ℝ, x ^ n = 1 → x ^ 2 = 1 := by
      intro x hx
      have : |x| ^ n = 1 := by rw [← abs_pow, hx, abs_one]
      have hx1 : |x| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg x) hn.ne').1 this
      rw [← sq_abs, hx1]; norm_num
    have hl2 := key l hl
    have hm2 := key m hm
    have : a ^ 2 = 0 := by rw [← h1]; nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  · rintro rfl
    have hm : m = -l := by linarith
    subst hm
    have hl : l ^ 2 = 1 := by nlinarith
    exact ⟨2, by norm_num, hl, by rw [neg_sq]; exact hl⟩

/-- `a = -1` is the inverse step of `a = 1`: its roots are the inverses. -/
theorem inverse_rule {l m : ℝ} (r : Roots 1 1 l m) : Roots (-1) 1 l⁻¹ m⁻¹ := by
  obtain ⟨h1, h2⟩ := r
  have hl : l ≠ 0 := by rintro rfl; norm_num at h2
  have hm : m ≠ 0 := by rintro rfl; norm_num at h2
  constructor
  · rw [inv_add_inv hl hm, h1, h2]; norm_num
  · rw [← mul_inv, h2]; norm_num

/-- Lucas numbers. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

theorem lucas_binet : ∀ n : ℕ, (lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n
  | 0 => by norm_num [lucas]
  | 1 => by simp [lucas]
  | (n + 2) => by
    have h1 := lucas_binet (n + 1)
    have h2 := lucas_binet n
    simp only [lucas, Int.cast_add, h1, h2]
    have e1 := goldenRatio_sq
    have e2 := goldenConj_sq
    calc goldenRatio ^ (n + 1) + goldenConj ^ (n + 1) + (goldenRatio ^ n + goldenConj ^ n)
        = goldenRatio ^ n * (goldenRatio + 1) + goldenConj ^ n * (goldenConj + 1) := by ring
      _ = _ := by rw [← e1, ← e2]; ring

theorem golden_roots : Roots 1 1 goldenRatio goldenConj :=
  ⟨goldenRatio_add_goldenConj, goldenRatio_mul_goldenConj⟩

/-- **Theorem 3.** The orbit of `(1, 1)` in Kruskal coordinates `T = (U+V)/2`, `X = (V-U)/2`. -/
theorem orbit_time (n : ℕ) : (goldenConj ^ n + goldenRatio ^ n) / 2 = lucas n / 2 := by
  rw [lucas_binet]; ring

theorem orbit_space (n : ℕ) :
    (goldenRatio ^ n - goldenConj ^ n) / 2 = √5 * Nat.fib n / 2 := by
  rw [Real.coe_fib_eq]
  have : (√5 : ℝ) ≠ 0 := by positivity
  field_simp

theorem orbit_product (n : ℕ) : goldenConj ^ n * goldenRatio ^ n = (-1) ^ n := by
  rw [← mul_pow, mul_comm, goldenRatio_mul_goldenConj]

/-- Even steps are on the singularity, and only there. -/
theorem even_on_singularity (n : ℕ) (hn : Even n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    goldenConj ^ n * goldenRatio ^ n = h ρ ↔ ρ = 0 := by
  rw [orbit_product, hn.neg_one_pow, eq_comm, singularity_iff hρ]

/-- Odd steps are outside the horizon, all at the mirror radius. -/
theorem odd_on_mirror (n : ℕ) (hn : Odd n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (e : goldenConj ^ n * goldenRatio ^ n = h ρ) : h ρ = -1 ∧ 1 < ρ := by
  rw [orbit_product, hn.neg_one_pow] at e
  exact ⟨e.symm, mirror_outside hρ e.symm⟩

/-- The invariant in integers. -/
theorem invariant (n : ℕ) : (lucas n) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1) ^ n := by
  have h1 := orbit_space n
  have h2 := lucas_binet n
  have h3 := orbit_product n
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : ((lucas n : ℝ)) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2 = 4 * (-1) ^ n := by
    have e : √5 * (Nat.fib n : ℝ) = goldenRatio ^ n - goldenConj ^ n := by linarith
    calc ((lucas n : ℝ)) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2
        = (lucas n : ℝ) ^ 2 - (√5 * (Nat.fib n : ℝ)) ^ 2 := by rw [mul_pow, h5]
      _ = 4 * (goldenConj ^ n * goldenRatio ^ n) := by rw [e, h2]; ring
      _ = _ := by rw [h3]
  exact_mod_cast this

/-- The radial mirror map of the literature, `(U,V) ↦ (-1/V, -1/U)`, fixes every odd point. -/
theorem odd_fixed_by_mirror_map (n : ℕ) (hn : Odd n) :
    -1 / goldenRatio ^ n = goldenConj ^ n ∧ -1 / goldenConj ^ n = goldenRatio ^ n := by
  have h3 := orbit_product n
  rw [hn.neg_one_pow] at h3
  have a : goldenRatio ^ n ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  have b : goldenConj ^ n ≠ 0 := pow_ne_zero _ goldenConj_ne_zero
  constructor
  · rw [div_eq_iff a]; linarith
  · rw [div_eq_iff b]; linarith

/-! ### Penrose (compactified) coordinates `arctan U`, `arctan V` -/

theorem conj_pow_even (n : ℕ) (hn : Even n) : goldenConj ^ n = (goldenRatio ^ n)⁻¹ := by
  have h3 := orbit_product n
  rw [hn.neg_one_pow] at h3
  exact eq_inv_of_mul_eq_one_left h3

theorem conj_pow_odd (n : ℕ) (hn : Odd n) : goldenConj ^ n = -(goldenRatio ^ n)⁻¹ := by
  have h3 := orbit_product n
  rw [hn.neg_one_pow] at h3
  have : (-goldenConj ^ n) * goldenRatio ^ n = 1 := by linarith
  have := eq_inv_of_mul_eq_one_left this
  linarith

/-- Even steps lie on the horizontal line `T' = π/2` (the singularity). -/
theorem penrose_even (n : ℕ) (hn : Even n) :
    arctan (goldenRatio ^ n) + arctan (goldenConj ^ n) = π / 2 := by
  rw [conj_pow_even n hn, arctan_inv_of_pos (pow_pos goldenRatio_pos n)]; ring

/-- Odd steps lie on the vertical line `X' = π/2` (the mirror radius). -/
theorem penrose_odd (n : ℕ) (hn : Odd n) :
    arctan (goldenRatio ^ n) - arctan (goldenConj ^ n) = π / 2 := by
  rw [conj_pow_odd n hn, arctan_neg, arctan_inv_of_pos (pow_pos goldenRatio_pos n)]; ring

/-- Both families converge to the same corner, future timelike infinity. -/
theorem penrose_limit :
    Filter.Tendsto (fun n : ℕ => (arctan (goldenRatio ^ n), arctan (goldenConj ^ n)))
      Filter.atTop (nhds (π / 2, 0)) := by
  have h1 : Filter.Tendsto (fun n : ℕ => arctan (goldenRatio ^ n)) Filter.atTop (nhds (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio)
  have h2 : Filter.Tendsto (fun n : ℕ => goldenConj ^ n) Filter.atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_lt]
    exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
  have h3 := (continuous_arctan.tendsto 0).comp h2
  rw [arctan_zero] at h3
  exact h1.prodMk_nhds h3

/-! ### The three turning rules (`b = -1`) close after 6, 4 and 3 steps -/

theorem turn_six : (!![1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = 1 := by decide
theorem turn_four : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 4 = 1 := by decide
theorem turn_three : (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1 := by decide

/-! ### Kerr, on the symmetry axis
`rm < rp` are the two horizons (`rm * rp = a²`, `rm + rp = 2M`). Up to a positive constant the
Kruskal product at the outer horizon is `K r` below, for `r > rm`. -/

noncomputable def K (rm rp r : ℝ) : ℝ :=
  (rp - r) * ((r - rm) ^ (-(rm / rp)) * exp ((rp - rm) / (rp * (rp + rm)) * r))

theorem K_deriv {rm rp r : ℝ} (h0 : 0 < rm) (h1 : rm < rp) (hr : rm < r) :
    HasDerivAt (K rm rp)
      (-((rp - rm) / (rp * (rp + rm))) * (r ^ 2 + rm * rp) *
        ((r - rm) ^ (-(rm / rp) - 1) * exp ((rp - rm) / (rp * (rp + rm)) * r))) r := by
  have hp : 0 < rp := h0.trans h1
  have hx : 0 < r - rm := sub_pos.2 hr
  have d1 : HasDerivAt (fun y : ℝ => rp - y) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub rp
  have d2 : HasDerivAt (fun y : ℝ => y - rm) 1 r := by
    simpa using (hasDerivAt_id r).sub_const rm
  have d3 := d2.rpow_const (p := -(rm / rp)) (Or.inl hx.ne')
  have d4 : HasDerivAt (fun y : ℝ => exp ((rp - rm) / (rp * (rp + rm)) * y))
      (exp ((rp - rm) / (rp * (rp + rm)) * r) * ((rp - rm) / (rp * (rp + rm)))) r := by
    have := ((hasDerivAt_id r).const_mul ((rp - rm) / (rp * (rp + rm)))).exp
    simpa using this
  have d5 := d1.mul (d3.mul d4)
  refine HasDerivAt.congr_deriv d5 ?_
  have e : (r - rm) ^ (-(rm / rp)) = (r - rm) ^ (-(rm / rp) - 1) * (r - rm) := by
    rw [← rpow_add_one hx.ne']; ring_nf
  simp only [Pi.mul_apply]
  rw [e]
  have hs : rp + rm ≠ 0 := by positivity
  have hp' := hp.ne'
  field_simp
  ring

theorem K_strictAnti {rm rp : ℝ} (h0 : 0 < rm) (h1 : rm < rp) :
    StrictAntiOn (K rm rp) (Set.Ioi rm) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi rm)
  · exact fun x hx => (K_deriv h0 h1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : rm < x := hx
    rw [(K_deriv h0 h1 hx').deriv]
    have hp : 0 < rp := h0.trans h1
    have a1 : 0 < (rp - rm) / (rp * (rp + rm)) := by
      have := sub_pos.2 h1; positivity
    have a2 : 0 < x ^ 2 + rm * rp := by positivity
    have a3 : 0 < (x - rm) ^ (-(rm / rp) - 1) * exp ((rp - rm) / (rp * (rp + rm)) * x) :=
      mul_pos (rpow_pos_of_pos (sub_pos.2 hx') _) (exp_pos _)
    have := mul_pos (mul_pos a1 a2) a3
    linarith

theorem K_top {rm rp : ℝ} (h0 : 0 < rm) (h1 : rm < rp) :
    Filter.Tendsto (K rm rp) (nhdsWithin rm (Set.Ioi rm)) Filter.atTop := by
  have hp : 0 < rp := h0.trans h1
  have t1 : Filter.Tendsto (fun r : ℝ => r - rm) (nhdsWithin rm (Set.Ioi rm))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Filter.Tendsto (fun r : ℝ => r - rm) (nhds rm) (nhds (rm - rm)) :=
        (continuous_id.sub continuous_const).tendsto rm
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : rm < r := hr
      exact Set.mem_Ioi.2 (sub_pos.2 hr')
  have t2 : Filter.Tendsto (fun r : ℝ => (r - rm) ^ (-(rm / rp))) (nhdsWithin rm (Set.Ioi rm))
      Filter.atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 (div_pos h0 hp))).comp t1
  have c1 : Filter.Tendsto (fun r : ℝ => (rp - r) * exp ((rp - rm) / (rp * (rp + rm)) * r))
      (nhdsWithin rm (Set.Ioi rm))
      (nhds ((rp - rm) * exp ((rp - rm) / (rp * (rp + rm)) * rm))) := by
    have : Continuous (fun r : ℝ => (rp - r) * exp ((rp - rm) / (rp * (rp + rm)) * r)) := by
      fun_prop
    exact (this.tendsto rm).mono_left nhdsWithin_le_nhds
  have := t2.atTop_mul_pos (mul_pos (sub_pos.2 h1) (exp_pos _)) c1
  refine this.congr (fun r => ?_)
  unfold K; ring

theorem K_bot {rm rp : ℝ} (h0 : 0 < rm) (h1 : rm < rp) :
    Filter.Tendsto (K rm rp) Filter.atTop Filter.atBot := by
  have hp : 0 < rp := h0.trans h1
  set k := (rp - rm) / (rp * (rp + rm)) with hk
  have a1 : 0 < k := by have := sub_pos.2 h1; positivity
  have t : Filter.Tendsto (fun r : ℝ => -(exp (k * r) / 2)) Filter.atTop Filter.atBot := by
    apply Filter.tendsto_neg_atTop_atBot.comp
    apply Filter.Tendsto.atTop_div_const (by norm_num)
    exact tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop a1)
  refine Filter.tendsto_atBot_mono' _ ?_ t
  filter_upwards [Filter.eventually_ge_atTop (2 * rp + 1)] with r hr
  have hx : 1 ≤ r - rm := by linarith
  have hx0 : 0 < r - rm := by linarith
  have e1 : (r - rm) ^ (-1 : ℝ) ≤ (r - rm) ^ (-(rm / rp)) := by
    apply rpow_le_rpow_of_exponent_le hx
    have : rm / rp ≤ 1 := (div_le_one hp).2 h1.le
    linarith
  rw [rpow_neg_one] at e1
  have e2 : (1:ℝ) / 2 ≤ (r - rp) * (r - rm)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hx0]; linarith
  have e3 : (1:ℝ) / 2 ≤ (r - rp) * (r - rm) ^ (-(rm / rp)) :=
    e2.trans (mul_le_mul_of_nonneg_left e1 (by linarith))
  have e4 := mul_le_mul_of_nonneg_right e3 (exp_pos (k * r)).le
  have : K rm rp r = -((r - rp) * (r - rm) ^ (-(rm / rp)) * exp (k * r)) := by
    unfold K; rw [← hk]; ring
  rw [this]; linarith

/-- **Theorem 4 (Kerr).** For two distinct horizons every radius `r > rm` has exactly one mirror
    radius `s > rm`; no singularity is met. -/
theorem kerr_mirror {rm rp : ℝ} (h0 : 0 < rm) (h1 : rm < rp) {r : ℝ} (_hr : rm < r) :
    ∃! s : ℝ, rm < s ∧ K rm rp s = -K rm rp r := by
  have hc : ContinuousOn (K rm rp) (Set.Ioi rm) :=
    fun x hx => (K_deriv h0 h1 hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx'⟩ : ∃ x, rm < x ∧ -K rm rp r ≤ K rm rp x := by
    have := ((K_top h0 h1).eventually_ge_atTop (-K rm rp r)).and self_mem_nhdsWithin
    obtain ⟨x, h2, h3⟩ := this.exists
    exact ⟨x, h3, h2⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y, rm < y ∧ K rm rp y ≤ -K rm rp r := by
    have := ((K_bot h0 h1).eventually_le_atBot (-K rm rp r)).and
      (Filter.eventually_gt_atTop rm)
    obtain ⟨y, h2, h3⟩ := this.exists
    exact ⟨y, h3, h2⟩
  obtain ⟨s, hs, e⟩ := (isPreconnected_Ioi (a := rm)).intermediate_value hy hx hc ⟨hy', hx'⟩
  refine ⟨s, ⟨hs, e⟩, ?_⟩
  rintro z ⟨hz, ez⟩
  exact (K_strictAnti h0 h1).injOn hz hs (by rw [ez, e])

theorem K_horizon (rm rp : ℝ) : K rm rp rp = 0 := by simp [K]

/-- The mirror takes the region between the horizons to the outside. -/
theorem kerr_inside_to_outside {rm rp r s : ℝ} (h0 : 0 < rm) (h1 : rm < rp) (hr : rm < r)
    (hr' : r < rp) (hs : rm < s) (e : K rm rp s = -K rm rp r) : rp < s := by
  have a : 0 < K rm rp r := by
    rw [← K_horizon rm rp]; exact K_strictAnti h0 h1 hr h1 hr'
  by_contra hn
  push Not at hn
  have : 0 ≤ K rm rp s := by
    rw [← K_horizon rm rp]; exact (K_strictAnti h0 h1).antitoneOn hs h1 hn
  linarith

/-- On the axis `F = (r² - 2Mr + a²)/(r² + a²)`; `F'` vanishes for `r > 0` only at `r = a`,
    the geometric mean of the two horizons. -/
theorem axis_extremum {M a r : ℝ} (hM : 0 < M) (ha : 0 < a) (hr : 0 < r) :
    ((2 * r - 2 * M) * (r ^ 2 + a ^ 2) - (r ^ 2 - 2 * M * r + a ^ 2) * (2 * r) = 0) ↔ r = a := by
  constructor
  · intro e
    have : (2 * M) * ((r - a) * (r + a)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h <;> linarith
  · rintro rfl; ring


/-! ### Kerr–Newman, on the symmetry axis (Theorem 5, statement and hand proof by Dotti)
`rm < rp` are the horizons, `A = a²`, and `rm * rp = a² + Q²`. Nothing below needs that last
relation except where it is stated, so the case `a = 0` (Reissner–Nordström) is included. -/

noncomputable def al (A rm rp : ℝ) : ℝ := (rp - rm) / (rp ^ 2 + A)
noncomputable def ex (A rm rp : ℝ) : ℝ := (rm ^ 2 + A) / (rp ^ 2 + A)
noncomputable def KN (A rm rp r : ℝ) : ℝ :=
  (rp - r) * ((r - rm) ^ (-(ex A rm rp)) * exp (al A rm rp * r))

theorem al_pos {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) : 0 < al A rm rp := by
  have hp : 0 < rp := h0.trans h1
  have := sub_pos.2 h1
  unfold al; positivity

theorem ex_pos {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) : 0 < ex A rm rp := by
  have hp : 0 < rp := h0.trans h1
  unfold ex; positivity

theorem ex_lt_one {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) : ex A rm rp < 1 := by
  have hp : 0 < rp := h0.trans h1
  unfold ex
  rw [div_lt_one (by positivity)]
  nlinarith

theorem KN_deriv {A rm rp r : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) (hr : rm < r) :
    HasDerivAt (KN A rm rp)
      (-(al A rm rp) * (r ^ 2 + A) *
        ((r - rm) ^ (-(ex A rm rp) - 1) * exp (al A rm rp * r))) r := by
  have hp : 0 < rp := h0.trans h1
  have hx : 0 < r - rm := sub_pos.2 hr
  have d1 : HasDerivAt (fun y : ℝ => rp - y) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub rp
  have d2 : HasDerivAt (fun y : ℝ => y - rm) 1 r := by
    simpa using (hasDerivAt_id r).sub_const rm
  have d3 := d2.rpow_const (p := -(ex A rm rp)) (Or.inl hx.ne')
  have d4 : HasDerivAt (fun y : ℝ => exp (al A rm rp * y))
      (exp (al A rm rp * r) * al A rm rp) r := by
    have := ((hasDerivAt_id r).const_mul (al A rm rp)).exp
    simpa using this
  have d5 := d1.mul (d3.mul d4)
  refine HasDerivAt.congr_deriv d5 ?_
  have e : (r - rm) ^ (-(ex A rm rp)) = (r - rm) ^ (-(ex A rm rp) - 1) * (r - rm) := by
    rw [← rpow_add_one hx.ne']; ring_nf
  simp only [Pi.mul_apply]
  rw [e]
  have key : -(r - rm) - (rp - r) * ex A rm rp + (rp - r) * (r - rm) * al A rm rp
      = -(al A rm rp) * (r ^ 2 + A) := by
    have hs : rp ^ 2 + A ≠ 0 := by positivity
    unfold al ex; field_simp; ring
  linear_combination ((r - rm) ^ (-(ex A rm rp) - 1) * exp (al A rm rp * r)) * key

theorem KN_strictAnti {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) :
    StrictAntiOn (KN A rm rp) (Set.Ioi rm) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi rm)
  · exact fun x hx => (KN_deriv hA h0 h1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : rm < x := hx
    rw [(KN_deriv hA h0 h1 hx').deriv]
    have a1 := al_pos hA h0 h1
    have hx0 : 0 < x := h0.trans hx'
    have a2 : 0 < x ^ 2 + A := by positivity
    have a3 : 0 < (x - rm) ^ (-(ex A rm rp) - 1) * exp (al A rm rp * x) :=
      mul_pos (rpow_pos_of_pos (sub_pos.2 hx') _) (exp_pos _)
    have := mul_pos (mul_pos a1 a2) a3
    linarith

theorem KN_top {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) :
    Filter.Tendsto (KN A rm rp) (nhdsWithin rm (Set.Ioi rm)) Filter.atTop := by
  have t1 : Filter.Tendsto (fun r : ℝ => r - rm) (nhdsWithin rm (Set.Ioi rm))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Filter.Tendsto (fun r : ℝ => r - rm) (nhds rm) (nhds (rm - rm)) :=
        (continuous_id.sub continuous_const).tendsto rm
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : rm < r := hr
      exact Set.mem_Ioi.2 (sub_pos.2 hr')
  have t2 : Filter.Tendsto (fun r : ℝ => (r - rm) ^ (-(ex A rm rp))) (nhdsWithin rm (Set.Ioi rm))
      Filter.atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 (ex_pos hA h0 h1))).comp t1
  have c1 : Filter.Tendsto (fun r : ℝ => (rp - r) * exp (al A rm rp * r))
      (nhdsWithin rm (Set.Ioi rm)) (nhds ((rp - rm) * exp (al A rm rp * rm))) := by
    have : Continuous (fun r : ℝ => (rp - r) * exp (al A rm rp * r)) := by fun_prop
    exact (this.tendsto rm).mono_left nhdsWithin_le_nhds
  have := t2.atTop_mul_pos (mul_pos (sub_pos.2 h1) (exp_pos _)) c1
  refine this.congr (fun r => ?_)
  unfold KN; ring

theorem KN_bot {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) :
    Filter.Tendsto (KN A rm rp) Filter.atTop Filter.atBot := by
  have a1 := al_pos hA h0 h1
  have a2 := ex_lt_one hA h0 h1
  set k := al A rm rp with hk
  have t : Filter.Tendsto (fun r : ℝ => -(exp (k * r) / 2)) Filter.atTop Filter.atBot := by
    apply Filter.tendsto_neg_atTop_atBot.comp
    apply Filter.Tendsto.atTop_div_const (by norm_num)
    exact tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop a1)
  refine Filter.tendsto_atBot_mono' _ ?_ t
  filter_upwards [Filter.eventually_ge_atTop (2 * rp + 1)] with r hr
  have hx : 1 ≤ r - rm := by linarith
  have hx0 : 0 < r - rm := by linarith
  have e1 : (r - rm) ^ (-1 : ℝ) ≤ (r - rm) ^ (-(ex A rm rp)) := by
    apply rpow_le_rpow_of_exponent_le hx
    linarith
  rw [rpow_neg_one] at e1
  have e2 : (1:ℝ) / 2 ≤ (r - rp) * (r - rm)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hx0]; linarith
  have e3 : (1:ℝ) / 2 ≤ (r - rp) * (r - rm) ^ (-(ex A rm rp)) :=
    e2.trans (mul_le_mul_of_nonneg_left e1 (by linarith))
  have e4 := mul_le_mul_of_nonneg_right e3 (exp_pos (k * r)).le
  have : KN A rm rp r = -((r - rp) * (r - rm) ^ (-(ex A rm rp)) * exp (k * r)) := by
    unfold KN; rw [← hk]; ring
  rw [this]; linarith

/-- **Theorem 5 (Kerr–Newman).** Every radius `r > rm` has exactly one mirror radius. -/
theorem kn_mirror {A rm rp : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) {r : ℝ} (_hr : rm < r) :
    ∃! s : ℝ, rm < s ∧ KN A rm rp s = -KN A rm rp r := by
  have hc : ContinuousOn (KN A rm rp) (Set.Ioi rm) :=
    fun x hx => (KN_deriv hA h0 h1 hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx'⟩ : ∃ x, rm < x ∧ -KN A rm rp r ≤ KN A rm rp x := by
    have := ((KN_top hA h0 h1).eventually_ge_atTop (-KN A rm rp r)).and self_mem_nhdsWithin
    obtain ⟨x, h2, h3⟩ := this.exists
    exact ⟨x, h3, h2⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y, rm < y ∧ KN A rm rp y ≤ -KN A rm rp r := by
    have := ((KN_bot hA h0 h1).eventually_le_atBot (-KN A rm rp r)).and
      (Filter.eventually_gt_atTop rm)
    obtain ⟨y, h2, h3⟩ := this.exists
    exact ⟨y, h3, h2⟩
  obtain ⟨s, hs, e⟩ := (isPreconnected_Ioi (a := rm)).intermediate_value hy hx hc ⟨hy', hx'⟩
  refine ⟨s, ⟨hs, e⟩, ?_⟩
  rintro z ⟨hz, ez⟩
  exact (KN_strictAnti hA h0 h1).injOn hz hs (by rw [ez, e])

/-- The outer horizon is the only radius that is its own mirror. -/
theorem kn_fixed_iff {A rm rp r : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) (hr : rm < r) :
    KN A rm rp r = -KN A rm rp r ↔ r = rp := by
  have z : KN A rm rp rp = 0 := by simp [KN]
  constructor
  · intro e
    exact (KN_strictAnti hA h0 h1).injOn hr h1 (by rw [z]; linarith)
  · rintro rfl; rw [z]; simp

/-- The mirror exchanges the two sides of the outer horizon. -/
theorem kn_exchanges {A rm rp r s : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) (hr : rm < r)
    (hs : rm < s) (e : KN A rm rp s = -KN A rm rp r) : r < rp ↔ rp < s := by
  have z : KN A rm rp rp = 0 := by simp [KN]
  have L := (KN_strictAnti hA h0 h1).lt_iff_gt (a := rp) (b := r) h1 hr
  have R := (KN_strictAnti hA h0 h1).lt_iff_gt (a := s) (b := rp) hs h1
  rw [z] at L R
  rw [← L, ← R]
  constructor <;> intro <;> linarith

/-- Without charge, `rm * rp = a²`, this is the Kerr product of Theorem 4. -/
theorem KN_uncharged {rm rp : ℝ} (h0 : 0 < rm) (h1 : rm < rp) (r : ℝ) :
    KN (rm * rp) rm rp r = K rm rp r := by
  have hp : 0 < rp := h0.trans h1
  have e1 : ex (rm * rp) rm rp = rm / rp := by
    unfold ex; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have e2 : al (rm * rp) rm rp = (rp - rm) / (rp * (rp + rm)) := by
    unfold al; congr 1; ring
  unfold KN K; rw [e1, e2]

/-- `K' = 2κ K / F` away from the outer horizon: `KN` is the Kruskal product of
    `ds² = -F dt² + dr²/F`, `F = (r - rp)(r - rm)/(r² + A)`. -/
theorem KN_ode {A rm rp r : ℝ} (hA : 0 ≤ A) (h0 : 0 < rm) (h1 : rm < rp) (hr : rm < r)
    (hn : r ≠ rp) :
    deriv (KN A rm rp) r = al A rm rp * KN A rm rp r / ((r - rp) * (r - rm) / (r ^ 2 + A)) := by
  rw [(KN_deriv hA h0 h1 hr).deriv]
  have hx : 0 < r - rm := sub_pos.2 hr
  have hr0 : 0 < r := h0.trans hr
  have e : (r - rm) ^ (-(ex A rm rp)) = (r - rm) ^ (-(ex A rm rp) - 1) * (r - rm) := by
    rw [← rpow_add_one hx.ne']; ring_nf
  unfold KN; rw [e]
  have h2 : r - rp ≠ 0 := sub_ne_zero.2 hn
  have h3 : r ^ 2 + A ≠ 0 := by positivity
  have h4 := hx.ne'
  field_simp
  ring

/-- The marked radius: `F = 1 - (2Mr - Q²)/(r² + a²)` has `F' = 0` for `r > 0` exactly where
    `M (r² - a²) = Q² r`, and there is exactly one such radius. -/
theorem kn_marker {M a Q : ℝ} (hM : 0 < M) (h : 0 < a ^ 2 + Q ^ 2) :
    ∃! r : ℝ, 0 < r ∧
      (2 * r - 2 * M) * (r ^ 2 + a ^ 2) - (r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2) * (2 * r) = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ Q ^ 4 + 4 * M ^ 2 * a ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (Q ^ 4 + 4 * M ^ 2 * a ^ 2)
  set w := √(Q ^ 4 + 4 * M ^ 2 * a ^ 2) with hw
  have pos : 0 < Q ^ 2 + w := by
    rcases (sq_nonneg Q).lt_or_eq with q | q
    · linarith
    · have ha : 0 < a ^ 2 := by linarith
      have : 0 < w := Real.sqrt_pos.2 (by positivity)
      linarith
  refine ⟨(Q ^ 2 + w) / (2 * M), ⟨by positivity, ?_⟩, ?_⟩
  · field_simp
    nlinarith [hs]
  · rintro y ⟨hy, e⟩
    have q : M * y ^ 2 - Q ^ 2 * y - M * a ^ 2 = 0 := by nlinarith [e]
    have f : (2 * M * y - Q ^ 2 - w) * (2 * M * y - Q ^ 2 + w) = 0 := by
      linear_combination (4 * M) * q - hs
    rcases mul_eq_zero.1 f with g | g
    · field_simp; linarith
    · exfalso
      have c : y * (M * y - Q ^ 2) = M * a ^ 2 := by linarith
      have : 0 ≤ M * y - Q ^ 2 := by
        by_contra hh; push Not at hh
        have := mul_neg_of_pos_of_neg hy hh
        nlinarith [mul_nonneg hM.le (sq_nonneg a)]
      have : 0 < M * y := by positivity
      linarith

/-- The marked radius lies strictly between the horizons. -/
theorem kn_marker_between {M a Q r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (h2 : a ^ 2 + Q ^ 2 < M ^ 2) (e : M * (r ^ 2 - a ^ 2) = Q ^ 2 * r) :
    r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2 < 0 := by
  by_contra hn
  push Not at hn
  have hq := sq_nonneg Q
  have ha := sq_nonneg a
  have hrM : r < M := by
    by_contra c; push Not at c
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 c), mul_nonneg hq (sub_nonneg.2 c),
      mul_nonneg hM.le (mul_nonneg hr.le (sub_nonneg.2 c)), mul_pos hM (sub_pos.2 h2)]
  have : 0 ≤ (r - M) * (r ^ 2 + a ^ 2) := by
    nlinarith [mul_nonneg hr.le hn]
  have hp : 0 < r ^ 2 + a ^ 2 := by positivity
  nlinarith [mul_pos (sub_pos.2 hrM) hp]

/-- One difference, one invariant: half the sum squared minus half the difference squared is the
    product of the two directions, and rescaling the directions by `k` and `1/k` keeps it. -/
theorem one_difference (p q : ℝ) : ((p + q) / 2) ^ 2 - ((p - q) / 2) ^ 2 = p * q := by ring

theorem one_invariant (p q : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ((k * p + q / k) / 2) ^ 2 - ((k * p - q / k) / 2) ^ 2 = p * q := by
  field_simp; ring

end HorizonStep

#print axioms HorizonStep.mirror_exists_unique
#print axioms HorizonStep.swaps_iff
#print axioms HorizonStep.returns_iff
#print axioms HorizonStep.even_on_singularity
#print axioms HorizonStep.odd_on_mirror
#print axioms HorizonStep.invariant
#print axioms HorizonStep.odd_fixed_by_mirror_map
#print axioms HorizonStep.penrose_even
#print axioms HorizonStep.penrose_odd
#print axioms HorizonStep.penrose_limit
#print axioms HorizonStep.turn_six
#print axioms HorizonStep.kerr_mirror
#print axioms HorizonStep.kerr_inside_to_outside
#print axioms HorizonStep.axis_extremum
#print axioms HorizonStep.kn_mirror
#print axioms HorizonStep.kn_fixed_iff
#print axioms HorizonStep.kn_exchanges
#print axioms HorizonStep.KN_uncharged
#print axioms HorizonStep.KN_ode
#print axioms HorizonStep.kn_marker
#print axioms HorizonStep.kn_marker_between
#print axioms HorizonStep.one_difference
#print axioms HorizonStep.one_invariant
