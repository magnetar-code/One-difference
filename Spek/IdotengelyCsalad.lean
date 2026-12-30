/-
  IdotengelyCsalad.lean
  Az idő-tengely logaritmikus lemaradása a teljes fémes családban, a megfordítás és a maradék
  teljes torlódási intervalluma.

  U(0) = 0, U(1) = 1, U(n+2) = a·U(n+1) + U(n);  β = (a + √(a²+4))/2.
  Pillér: U(k) vagy 2·U(k), k ≥ 1.  D(a, v) = a pillérek száma 1…v között, H = v − D.

  Az állítások Dotti (OpenAI) 2026-12-25-i és 26-i jegyzeteiből valók; formalizálás: Opus (Anthropic).
  Előzmény: Andrica, Bagdasar, Ţurcaş (2021), An. Şt. Univ. Ovidius Constanţa 29(1), 17–36, 3. és
  6. tétel: egyetlen ilyen sorozat pontos számlálása és logaritmikus növekedése.
  Molnár Gábor: „Egy különbség, két irány, egy invariáns”.
-/
import Spek.IdotengelyLogaritmus

namespace IdoCsalad

open Real Filter Topology Set

/-! ## I. Általános lemma: a maradék torlódási halmaza -/

section Altalanos

variable {β κ τ K : ℝ} {u w : ℕ → ℕ} {D : ℕ → ℝ} {m0 : ℕ}

/-- Ha u → ∞, minden elég nagy v valamelyik (tetszőlegesen késői) fordulaton áll. -/
lemma cover (hu : Tendsto u atTop atTop) (M : ℕ) :
    ∀ᶠ v in atTop, ∃ m, M ≤ m ∧ u m ≤ v ∧ v < u (m + 1) := by
  filter_upwards [eventually_ge_atTop (u M)] with v hv
  have hex : ∃ n, v < u (M + n + 1) := by
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hu (v + 1)).exists_forall_of_atTop
    exact ⟨n, lt_of_lt_of_le (Nat.lt_succ_self v) (hn _ (by omega))⟩
  classical
  refine ⟨M + Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hp
  · rw [h0]; exact hv
  · have := Nat.find_min hex (Nat.sub_lt hp one_pos)
    rw [show M + (Nat.find hex - 1) + 1 = M + Nat.find hex by omega] at this
    exact not_lt.mp this

/-- log_β x(m) − m határértéke x(m)/β^m határértékéből. -/
lemma log_lim (hβ : 1 < β) {c : ℝ} (hc : 0 < c) {x : ℕ → ℕ}
    (hx : Tendsto (fun m => (x m : ℝ) / β ^ m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => logb β (x m) - m) atTop (𝓝 (logb β c)) := by
  have h2 := (hx.log hc.ne').div_const (Real.log β)
  refine (tendsto_congr' ?_).mp h2
  filter_upwards [hx.eventually_const_lt hc] with m hm
  have hb : (0 : ℝ) < β ^ m := by positivity
  have hx0 : (x m : ℝ) ≠ 0 := by
    intro h; rw [h, zero_div] at hm; exact lt_irrefl _ hm
  have hl : Real.log β ≠ 0 := (Real.log_pos hβ).ne'
  rw [Real.log_div hx0 hb.ne', Real.log_pow]
  unfold Real.logb; field_simp

/-- **A maradék torlódási halmaza.** Ha a lemaradás az m-edik fordulaton 2m + K, a második
pillér után 2m + K + 1, akkor D(v) − 2·log_β v torlódási értékei pontosan egy zárt intervallumot
töltenek ki. -/
theorem cluster_set (hβ : 1 < β) (hκ : 0 < κ) (hτ1 : 1 < τ) (hτ2 : τ < β)
    (hu : Tendsto (fun m => (u m : ℝ) / β ^ m) atTop (𝓝 κ))
    (hw : Tendsto (fun m => (w m : ℝ) / β ^ m) atTop (𝓝 (κ * τ)))
    (hD1 : ∀ m v, m0 ≤ m → u m ≤ v → v < w m → D v = 2 * m + K)
    (hD2 : ∀ m v, m0 ≤ m → w m ≤ v → v < u (m + 1) → D v = 2 * m + K + 1)
    {A B : ℝ} (hA : A = K - 2 * logb β κ) (hB : B = A + 1 - 2 * logb β τ) :
    {y | MapClusterPt y atTop (fun v : ℕ => D v - 2 * logb β v)} =
      Icc (min A B - 1) (max A B) := by
  have hβ0 : 0 < β := by linarith
  have hτ0 : 0 < τ := by linarith
  have hpow : Tendsto (fun m : ℕ => β ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hβ
  have hu' : Tendsto (fun m => (u (m + 1) : ℝ) / β ^ m) atTop (𝓝 (κ * β)) := by
    have := (hu.comp (tendsto_add_atTop_nat 1)).mul_const β
    refine (tendsto_congr fun m => ?_).mp this
    simp only [Function.comp, pow_succ]; field_simp
  have huinf : Tendsto u atTop atTop := by
    have h := Tendsto.pos_mul_atTop hκ hu hpow
    have h' : Tendsto (fun m => (u m : ℝ)) atTop atTop := by
      refine (tendsto_congr fun m => ?_).mp h
      have : β ^ m ≠ 0 := by positivity
      field_simp
    exact tendsto_natCast_atTop_iff.mp h'
  have lτ1 : 0 < logb β τ := Real.logb_pos hβ hτ1
  have lτ2 : logb β τ < 1 := by
    rw [Real.logb_lt_iff_lt_rpow hβ hτ0, Real.rpow_one]; exact hτ2
  have eκτ : logb β (κ * τ) = logb β κ + logb β τ := Real.logb_mul hκ.ne' hτ0.ne'
  have eκβ : logb β (κ * β) = logb β κ + 1 := by
    rw [Real.logb_mul hκ.ne' hβ0.ne', Real.logb_self_eq_one hβ]
  have Lu := log_lim hβ hκ hu
  have Lw := log_lim hβ (by positivity) hw
  have Lu' : Tendsto (fun m : ℕ => logb β (u (m + 1)) - m) atTop (𝓝 (logb β (κ * β))) :=
    log_lim hβ (x := fun m => u (m + 1)) (by positivity) hu'
  rw [eκτ] at Lw
  rw [eκβ] at Lu'
  have upos : ∀ᶠ m in atTop, 0 < u m := huinf.eventually_gt_atTop 0
  have wpos : ∀ᶠ m in atTop, 0 < w m := by
    filter_upwards [hw.eventually_const_lt (by positivity : (0 : ℝ) < κ * τ)] with m hm
    rcases Nat.eq_zero_or_pos (w m) with h | h
    · rw [h, Nat.cast_zero, zero_div] at hm; exact absurd hm (lt_irrefl _)
    · exact h
  -- felső és alsó korlát
  have bound : ∀ ε > 0, ∀ᶠ v : ℕ in atTop,
      min A B - 1 - ε ≤ D v - 2 * logb β v ∧ D v - 2 * logb β v ≤ max A B + ε := by
    intro ε hε
    have e1 := Lu.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have e2 := Lw.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have e3 := Lu'.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨M, hM⟩ := ((e1.and (e2.and e3)).and
      (upos.and (wpos.and (eventually_ge_atTop m0)))).exists_forall_of_atTop
    filter_upwards [cover huinf M] with v hv
    obtain ⟨m, hMm, h1, h2⟩ := hv
    obtain ⟨⟨b1, b2, b3⟩, hpos, hwp, hm0⟩ := hM m hMm
    simp only [Real.dist_eq, abs_lt] at b1 b2 b3
    have mA := min_le_left A B
    have mB := min_le_right A B
    have MA := le_max_left A B
    have MB := le_max_right A B
    have uR : (0 : ℝ) < u m := by exact_mod_cast hpos
    have vR : (0 : ℝ) < v := lt_of_lt_of_le uR (by exact_mod_cast h1)
    have luv : logb β (u m) ≤ logb β v :=
      (Real.logb_le_logb hβ uR vR).mpr (by exact_mod_cast h1)
    have lvu : logb β v ≤ logb β (u (m + 1)) :=
      (Real.logb_le_logb hβ vR (by exact_mod_cast (by omega : 0 < u (m + 1)))).mpr
        (by exact_mod_cast h2.le)
    rcases Nat.lt_or_ge v (w m) with h | h
    · have lvw : logb β v ≤ logb β (w m) :=
        (Real.logb_le_logb hβ vR (by exact_mod_cast (by omega : 0 < w m))).mpr
          (by exact_mod_cast h.le)
      rw [hD1 m v hm0 h1 h]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · rw [hD2 m v hm0 h h2]
      constructor
      · linarith [b3.1, b3.2]
      · have lwv : logb β (w m) ≤ logb β v :=
          (Real.logb_le_logb hβ (by exact_mod_cast hwp) vR).mpr (by exact_mod_cast h)
        linarith [b2.1, b2.2]
  -- minden belső érték elérhető
  have reach : ∀ s, 0 < s → ∀ i : ℝ,
      (∀ᶠ m : ℕ in atTop, D ⌊s * κ * β ^ m⌋₊ = 2 * m + K + i) →
      MapClusterPt (A + i - 2 * logb β s) atTop (fun v : ℕ => D v - 2 * logb β v) := by
    intro s hs i hD
    have hc : 0 < s * κ := by positivity
    have hfl : Tendsto (fun m : ℕ => ((⌊s * κ * β ^ m⌋₊ : ℕ) : ℝ) / β ^ m) atTop (𝓝 (s * κ)) :=
      (tendsto_nat_floor_mul_div_atTop hc.le).comp hpow
    have hl := log_lim hβ (x := fun m => ⌊s * κ * β ^ m⌋₊) hc hfl
    have hv : Tendsto (fun m : ℕ => ⌊s * κ * β ^ m⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hpow.const_mul_atTop hc)
    refine MapClusterPt.of_comp hv (Tendsto.mapClusterPt ?_)
    have h3 := (hl.const_mul (-2)).const_add (K + i)
    have e : K + i + -2 * logb β (s * κ) = A + i - 2 * logb β s := by
      rw [Real.logb_mul hs.ne' hκ.ne', hA]; ring
    rw [e] at h3
    refine (tendsto_congr' ?_).mp h3
    filter_upwards [hD] with m hm
    simp only [Function.comp]; rw [hm]; ring
  have floorlt : ∀ s c : ℝ, 0 < s → s < c → ∀ x : ℕ → ℕ,
      Tendsto (fun m => (x m : ℝ) / β ^ m) atTop (𝓝 (κ * c)) →
      ∀ᶠ m : ℕ in atTop, ⌊s * κ * β ^ m⌋₊ < x m := by
    intro s c hs hsc x hx
    have : s * κ < κ * c := by nlinarith
    filter_upwards [hx.eventually_const_lt this] with m hm
    have hb : (0 : ℝ) < β ^ m := by positivity
    rw [lt_div_iff₀ hb] at hm
    exact (Nat.floor_lt (by positivity)).mpr hm
  have lefloor : ∀ s c : ℝ, 0 < s → c < s → ∀ x : ℕ → ℕ,
      Tendsto (fun m => (x m : ℝ) / β ^ m) atTop (𝓝 (κ * c)) →
      ∀ᶠ m : ℕ in atTop, x m ≤ ⌊s * κ * β ^ m⌋₊ := by
    intro s c hs hsc x hx
    have : κ * c < s * κ := by nlinarith
    filter_upwards [hx.eventually_lt_const this] with m hm
    have hb : (0 : ℝ) < β ^ m := by positivity
    rw [div_lt_iff₀ hb] at hm
    exact Nat.le_floor hm.le
  have hu1 : Tendsto (fun m => (u m : ℝ) / β ^ m) atTop (𝓝 (κ * 1)) := by rwa [mul_one]
  have closed : IsClosed {y | MapClusterPt y atTop (fun v : ℕ => D v - 2 * logb β v)} :=
    isClosed_setOfPred_clusterPt
  have rp : ∀ t : ℝ, 0 < β ^ t := fun t => Real.rpow_pos_of_pos hβ0 t
  have τe : β ^ logb β τ = τ := Real.rpow_logb hβ0 hβ.ne' hτ0
  -- első szakasz: (B − 1, A)
  have part1 : Icc (B - 1) A ⊆ {y | MapClusterPt y atTop (fun v : ℕ => D v - 2 * logb β v)} := by
    rw [← closure_Ioo (by rw [hB]; linarith : B - 1 ≠ A)]
    refine closed.closure_subset_iff.mpr ?_
    rintro y ⟨hy1, hy2⟩
    set t := (A - y) / 2 with ht
    have t1 : 0 < t := by rw [ht]; linarith
    have t2 : t < logb β τ := by rw [ht]; linarith
    have s1 : 1 < β ^ t := Real.one_lt_rpow hβ t1
    have s2 : β ^ t < τ := by
      calc β ^ t < β ^ logb β τ := Real.rpow_lt_rpow_of_exponent_lt hβ t2
        _ = τ := τe
    have h := reach (β ^ t) (rp t) 0 (by
      filter_upwards [floorlt _ τ (rp t) s2 w hw, lefloor _ 1 (rp t) s1 u hu1,
        eventually_ge_atTop m0] with m a b c
      rw [hD1 m _ c b a, add_zero])
    rw [Real.logb_rpow hβ0 hβ.ne'] at h
    have e : A + 0 - 2 * t = y := by rw [ht]; ring
    rwa [e] at h
  -- második szakasz: (A − 1, B)
  have part2 : Icc (A - 1) B ⊆ {y | MapClusterPt y atTop (fun v : ℕ => D v - 2 * logb β v)} := by
    rw [← closure_Ioo (by rw [hB]; intro h; linarith : A - 1 ≠ B)]
    refine closed.closure_subset_iff.mpr ?_
    rintro y ⟨hy1, hy2⟩
    set t := (A + 1 - y) / 2 with ht
    have t1 : logb β τ < t := by rw [ht]; linarith
    have t2 : t < 1 := by rw [ht]; linarith
    have s1 : τ < β ^ t := by
      calc τ = β ^ logb β τ := τe.symm
        _ < β ^ t := Real.rpow_lt_rpow_of_exponent_lt hβ t1
    have s2 : β ^ t < β := by
      calc β ^ t < β ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hβ t2
        _ = β := Real.rpow_one β
    have h := reach (β ^ t) (rp t) 1 (by
      filter_upwards [floorlt _ β (rp t) s2 (fun m => u (m + 1)) hu',
        lefloor _ τ (rp t) s1 w hw, eventually_ge_atTop m0] with m a b c
      rw [hD2 m _ c b a])
    rw [Real.logb_rpow hβ0 hβ.ne'] at h
    have e : A + 1 - 2 * t = y := by rw [ht]; ring
    rwa [e] at h
  apply Subset.antisymm
  · intro y hy
    rw [mem_ofPred_eq, mapClusterPt_iff_frequently] at hy
    constructor
    · by_contra hc
      push Not at hc
      set ε := (min A B - 1 - y) / 2 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      obtain ⟨v, h1, h2⟩ := ((hy (Iio (y + ε)) (Iio_mem_nhds (by linarith))).and_eventually
        (bound ε hε0)).exists
      have h1' : D v - 2 * logb β v < y + ε := h1
      linarith [h2.1]
    · by_contra hc
      push Not at hc
      set ε := (y - max A B) / 2 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      obtain ⟨v, h1, h2⟩ := ((hy (Ioi (y - ε)) (Ioi_mem_nhds (by linarith))).and_eventually
        (bound ε hε0)).exists
      have h1' : y - ε < D v - 2 * logb β v := h1
      linarith [h2.2]
  · rintro y ⟨h1, h2⟩
    have hBA1 : A - 1 ≤ B := by rw [hB]; linarith
    have hBA2 : B - 1 ≤ A := by rw [hB]; linarith
    rcases le_total A B with h | h
    · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
      exact part2 ⟨h1, h2⟩
    · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
      exact part1 ⟨h1, h2⟩

end Altalanos

/-! ## II. A fémes család -/

/-- U(0) = 0, U(1) = 1, U(n+2) = a·U(n+1) + U(n). -/
def U (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * U a (n + 1) + U a n

lemma U_rec (a n : ℕ) : U a (n + 2) = a * U a (n + 1) + U a n := rfl

theorem U_one : ∀ n, U 1 n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [U_rec, U_one (n + 1), U_one n, Nat.fib_add_two]; ring

lemma U_pos {a : ℕ} (ha : 1 ≤ a) : ∀ n, 1 ≤ U a (n + 1)
  | 0 => le_rfl
  | n + 1 => by
    have h := U_pos ha n
    rw [U_rec]; nlinarith [Nat.zero_le (U a n)]

/-- a ≥ 2-re 2U(n) ≤ U(n+1), egyenlőség csak a = 2, n = 1 (vagy n = 0). -/
lemma two_U_le {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : 2 * U a (n + 1) ≤ U a (n + 2) := by
  rw [U_rec]; nlinarith [Nat.zero_le (U a n), Nat.zero_le (U a (n + 1))]

lemma two_U_lt {a : ℕ} (ha : 2 ≤ a) (n : ℕ) (h : 3 ≤ a ∨ 1 ≤ n) :
    2 * U a (n + 1) < U a (n + 2) := by
  have p := U_pos (by omega : 1 ≤ a) n
  rw [U_rec]
  rcases h with h | h
  · nlinarith [Nat.zero_le (U a n)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have q := U_pos (by omega : 1 ≤ a) k
    nlinarith

lemma U_lt_succ {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : U a n < U a (n + 1) := by
  cases n with
  | zero => exact Nat.one_pos
  | succ n =>
    have := two_U_le ha n
    have := U_pos (by omega : 1 ≤ a) n
    show U a (n + 1) < U a (n + 2)
    omega

lemma U_strict {a : ℕ} (ha : 2 ≤ a) : StrictMono (U a) := strictMono_nat_of_lt_succ (U_lt_succ ha)

/-- Pillér: U(k) vagy 2U(k), k ≥ 1. -/
def Piller (a v : ℕ) : Prop := (∃ k, 1 ≤ k ∧ U a k = v) ∨ (∃ k, 1 ≤ k ∧ 2 * U a k = v)

open Classical in
/-- A pillérek száma 1…v között: a lemaradás. -/
noncomputable def Dn (a v : ℕ) : ℕ := ((Finset.Icc 1 v).filter (Piller a)).card

open Classical in
/-- Az idő-tengely: a kimaradó számok száma 1…v között. -/
noncomputable def Hn (a v : ℕ) : ℕ := ((Finset.Icc 1 v).filter fun n => ¬ Piller a n).card

theorem Hn_add_Dn (a v : ℕ) : Dn a v + Hn a v = v := by
  classical
  unfold Dn Hn
  rw [Finset.card_filter_add_card_filter_not]; simp

/-- Az a = 1 eset a Molnár-diagram idő-tengelye. -/
theorem Hn_one (v : ℕ) : Hn 1 v = Idotengely.Hc v := by
  classical
  unfold Hn Idotengely.Hc Idotengely.Kc
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Piller, U_one, Idotengely.Kimarado]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    push Not at h
    refine ⟨by omega, fun m hm => ?_, fun m hm => ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at hm; omega
      · exact h.1 m hp hm
    · rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at hm; omega
      · exact h.2 m hp hm
  · rintro ⟨h2, h, h'⟩
    refine ⟨⟨?_, by omega⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hp
      · exact absurd Nat.fib_zero (h 0)
      · exact hp
    · push Not
      exact ⟨fun k _ => h k, fun k _ => h' k⟩

lemma Dn_one (v : ℕ) : (Dn 1 v : ℝ) = Idotengely.D v := by
  have h : (Dn 1 v : ℝ) + Hn 1 v = v := by exact_mod_cast Hn_add_Dn 1 v
  unfold Idotengely.D; rw [← Hn_one]; linarith

/-- A pillérek felsorolása a fordulaton: U(1…m) és 2U(1…k). -/
lemma piller_enum {a : ℕ} (ha : 2 ≤ a) {m k v : ℕ} (h1 : U a m ≤ v) (h2 : v < U a (m + 1))
    (h3 : 2 * U a k ≤ v) (h4 : v < 2 * U a (k + 1)) :
    ∀ n, (n ∈ Finset.Icc 1 v ∧ Piller a n) ↔
      n ∈ (Finset.Icc 1 m).image (U a) ∪ (Finset.Icc 1 k).image fun j => 2 * U a j := by
  have hs := U_strict ha
  intro n
  simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Piller]
  constructor
  · rintro ⟨⟨_, hn⟩, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩
    · left; refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      by_contra hc
      have := hs.monotone (show m + 1 ≤ j by omega); omega
    · right; refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      by_contra hc
      have := hs.monotone (show k + 1 ≤ j by omega); omega
  · rintro (⟨j, ⟨hj, hjm⟩, rfl⟩ | ⟨j, ⟨hj, hjk⟩, rfl⟩)
    · have p := hs.monotone hj
      have q := hs.monotone hjm
      have : U a 1 = 1 := rfl
      exact ⟨⟨by omega, by omega⟩, Or.inl ⟨j, hj, rfl⟩⟩
    · have p := hs.monotone hj
      have q := hs.monotone hjk
      have : U a 1 = 1 := rfl
      exact ⟨⟨by omega, by omega⟩, Or.inr ⟨j, hj, rfl⟩⟩

/-- U(i) = 2U(j) csak a = 2, i = 2, j = 1 esetén (a ≥ 2, j ≥ 1). -/
lemma overlap {a : ℕ} (ha : 2 ≤ a) {i j : ℕ} (hj : 1 ≤ j) (h : U a i = 2 * U a j) :
    a = 2 ∧ i = 2 ∧ j = 1 := by
  have hs := U_strict ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have p := U_pos (by omega : 1 ≤ a) j
  have l := two_U_le ha j
  have i1 : j + 1 < i := hs.lt_iff_lt.mp (by omega)
  have i2 : i ≤ j + 2 := hs.le_iff_le.mp (by omega)
  have hi : i = j + 2 := by omega
  subst hi
  have : ¬ (3 ≤ a ∨ 1 ≤ j) := fun hc => by have := two_U_lt ha j hc; omega
  omega

lemma Dn_count {a : ℕ} (ha : 2 ≤ a) {m k v : ℕ} (h1 : U a m ≤ v) (h2 : v < U a (m + 1))
    (h3 : 2 * U a k ≤ v) (h4 : v < 2 * U a (k + 1)) :
    Dn a v + (if a = 2 ∧ 2 ≤ m ∧ 1 ≤ k then 1 else 0) = m + k := by
  classical
  have hs := U_strict ha
  have e : (Finset.Icc 1 v).filter (Piller a) =
      (Finset.Icc 1 m).image (U a) ∪ (Finset.Icc 1 k).image fun j => 2 * U a j := by
    ext n; rw [Finset.mem_filter]; exact piller_enum ha h1 h2 h3 h4 n
  have c1 : ((Finset.Icc 1 m).image (U a)).card = m := by
    rw [Finset.card_image_of_injective _ hs.injective]; simp
  have c2 : ((Finset.Icc 1 k).image fun j => 2 * U a j).card = k := by
    rw [Finset.card_image_of_injective _ (fun x y h => hs.injective (by
      have : 2 * U a x = 2 * U a y := h
      omega))]; simp
  have c3 : (((Finset.Icc 1 m).image (U a)) ∩ ((Finset.Icc 1 k).image fun j => 2 * U a j)).card =
      if a = 2 ∧ 2 ≤ m ∧ 1 ≤ k then 1 else 0 := by
    split_ifs with hc
    · rw [Finset.card_eq_one]
      refine ⟨2, ?_⟩
      ext n
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, _, hi⟩, j, ⟨hj, _⟩, hj'⟩
        obtain ⟨rfl, rfl, rfl⟩ := overlap ha hj (hi.trans hj'.symm)
        rw [← hj']; rfl
      · rintro rfl
        obtain ⟨rfl, hm, hk⟩ := hc
        exact ⟨⟨2, ⟨by omega, hm⟩, rfl⟩, 1, ⟨le_rfl, hk⟩, rfl⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro n
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Icc]
      rintro ⟨⟨i, ⟨_, him⟩, hi⟩, j, ⟨hj, hjk⟩, hj'⟩
      obtain ⟨rfl, rfl, rfl⟩ := overlap ha hj (hi.trans hj'.symm)
      exact hc ⟨rfl, him, hjk⟩
  have := Finset.card_union_add_card_inter ((Finset.Icc 1 m).image (U a))
    ((Finset.Icc 1 k).image fun j => 2 * U a j)
  unfold Dn
  rw [e]
  omega

/-- **Zárt alak, a ≥ 3:** D = 2m − 1 + [v ≥ 2U(m)] (m ≥ 1). -/
theorem Dn_closed_ge3 {a : ℕ} (ha : 3 ≤ a) {m v : ℕ} (hm : 1 ≤ m) (h1 : U a m ≤ v)
    (h2 : v < U a (m + 1)) : Dn a v + 1 = 2 * m + (if 2 * U a m ≤ v then 1 else 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have ha2 : 2 ≤ a := by omega
  split_ifs with h
  · have := Dn_count ha2 h1 h2 h (by have := U_lt_succ ha2 (n + 1); omega)
    rw [ite_eq_right (by omega)] at this; omega
  · have l : 2 * U a n ≤ U a (n + 1) := by
      cases n with
      | zero => simp [U]
      | succ n => exact two_U_le ha2 n
    have := Dn_count ha2 (k := n) h1 h2 (by omega) (by omega)
    rw [ite_eq_right (by omega)] at this; omega

/-- **Zárt alak, Pell (a = 2):** D = 2m − 2 + [v ≥ 2U(m)] (m ≥ 2). -/
theorem Dn_closed_pell {m v : ℕ} (hm : 2 ≤ m) (h1 : U 2 m ≤ v) (h2 : v < U 2 (m + 1)) :
    Dn 2 v + 2 = 2 * m + (if 2 * U 2 m ≤ v then 1 else 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  split_ifs with h
  · have := Dn_count le_rfl h1 h2 h (by have := U_lt_succ (le_refl 2) (n + 2); omega)
    rw [ite_eq_left (by omega)] at this; omega
  · have l := two_U_le (le_refl 2) n
    have := Dn_count le_rfl (k := n + 1) h1 h2 (by omega) (not_le.mp h)
    rw [ite_eq_left (by omega)] at this; omega

/-! ### A növekedési szám és a Binet-képlet -/

/-- Δ = √(a² + 4), β = (a + Δ)/2. -/
noncomputable def Δ (a : ℕ) : ℝ := √((a : ℝ) ^ 2 + 4)
noncomputable def bet (a : ℕ) : ℝ := (a + Δ a) / 2

lemma Δ_sq (a : ℕ) : Δ a ^ 2 = (a : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
lemma Δ_pos (a : ℕ) : 0 < Δ a := Real.sqrt_pos.mpr (by positivity)
lemma bet_sq (a : ℕ) : bet a ^ 2 = a * bet a + 1 := by
  unfold bet; linear_combination (1 / 4 : ℝ) * Δ_sq a
lemma two_le_Δ (a : ℕ) : 2 ≤ Δ a := by
  have := Δ_sq a; have := Δ_pos a; nlinarith [sq_nonneg (a : ℝ)]
lemma bet_pos (a : ℕ) : 0 < bet a := by
  have := Δ_pos a; unfold bet; positivity
lemma bet_gt_one {a : ℕ} (ha : 1 ≤ a) : 1 < bet a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have := two_le_Δ a; unfold bet; linarith

lemma bet_one : bet 1 = goldenRatio := by
  unfold bet Δ Real.goldenRatio; norm_num

/-- a visszaolvasása β-ból: a = β − 1/β. -/
theorem a_of_bet (a : ℕ) : (a : ℝ) = bet a - (bet a)⁻¹ := by
  have h := bet_sq a; have p := (bet_pos a).ne'
  field_simp; linarith

theorem binet (a : ℕ) : ∀ n, (U a n : ℝ) * Δ a = bet a ^ n - (-(bet a)⁻¹) ^ n := by
  have p := (bet_pos a).ne'
  have hb := bet_sq a
  have hc : (-(bet a)⁻¹) ^ 2 = a * (-(bet a)⁻¹) + 1 := by
    field_simp; linarith
  have h1 : Δ a = bet a - (-(bet a)⁻¹) := by
    have : (bet a)⁻¹ = bet a - a := by have := a_of_bet a; linarith
    rw [this]; unfold bet; ring
  have key : ∀ n, (U a n : ℝ) * Δ a = bet a ^ n - (-(bet a)⁻¹) ^ n ∧
      (U a (n + 1) : ℝ) * Δ a = bet a ^ (n + 1) - (-(bet a)⁻¹) ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [U], by simp only [U, zero_add, pow_one, Nat.cast_one, one_mul]; exact h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : (U a (n + 1 + 1) : ℝ) = a * U a (n + 1) + U a n := by
        exact_mod_cast U_rec a n
      rw [e]
      linear_combination (a : ℝ) * ih.2 + ih.1 - bet a ^ n * hb + (-(bet a)⁻¹) ^ n * hc
  exact fun n => (key n).1

lemma U_div {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun m => (U a m : ℝ) / bet a ^ m) atTop (𝓝 (Δ a)⁻¹) := by
  have p := bet_pos a
  have g := bet_gt_one ha
  have hr : Tendsto (fun n : ℕ => (-(bet a)⁻¹ / bet a) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_div, abs_neg, abs_of_pos p, abs_of_pos (inv_pos.mpr p), div_lt_one p]
    exact (inv_lt_one_of_one_lt₀ g).trans g
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul_const (Δ a)⁻¹
  rw [sub_zero, one_mul] at h
  refine (tendsto_congr fun n => ?_).mp h
  have b := binet a n
  have d := (Δ_pos a).ne'
  have q : bet a ^ n ≠ 0 := pow_ne_zero _ p.ne'
  rw [div_pow]
  generalize (-(bet a)⁻¹) ^ n = c at b ⊢
  field_simp
  linarith

/-! ### A maradék torlódási intervalluma a családban -/

/-- A Fibonacci-eset: a torlódási értékek halmaza [2log_φ√5 − 6, 2log_φ√5 − 2log_φ2 − 2]
≈ [−2,655, −1,536]. -/
theorem fib_cluster :
    {y | MapClusterPt y atTop (fun v : ℕ => Idotengely.D v - 2 * logb goldenRatio v)} =
      Icc (2 * logb goldenRatio (√5) - 5 - 1)
        (2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2) := by
  have g0 : (0 : ℝ) < goldenRatio := goldenRatio_pos
  have g1 := one_lt_goldenRatio
  have g2 := goldenRatio_lt_two
  have gs := goldenRatio_sq
  have s5 : (0 : ℝ) < √5 := by positivity
  have hΔ : Δ 1 = √5 := by unfold Δ; norm_num
  have hu : Tendsto (fun m => (Nat.fib m : ℝ) / goldenRatio ^ m) atTop (𝓝 (√5)⁻¹) := by
    have := U_div (le_refl 1); rw [hΔ, bet_one] at this
    simpa only [U_one] using this
  have hw : Tendsto (fun m => ((2 * Nat.fib (m - 1) : ℕ) : ℝ) / goldenRatio ^ m) atTop
      (𝓝 ((√5)⁻¹ * (2 / goldenRatio))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have := hu.mul_const (2 / goldenRatio)
    refine (tendsto_congr fun m => ?_).mp this
    simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp
  have key := cluster_set (β := goldenRatio) (κ := (√5)⁻¹) (τ := 2 / goldenRatio) (K := -5)
    (u := Nat.fib) (w := fun m => 2 * Nat.fib (m - 1)) (D := Idotengely.D) (m0 := 4)
    (A := 2 * logb goldenRatio (√5) - 5)
    (B := 2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2) g1 (by positivity)
    (by rw [lt_div_iff₀ g0]; linarith) (by rw [div_lt_iff₀ g0]; nlinarith) hu hw
    (by
      intro m v hm h1 h2
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h2' : v < 2 * Nat.fib (t + 3) := h2
      have e4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
      have e5 : Nat.fib (t + 5) = Nat.fib (t + 3) + Nat.fib (t + 4) := Nat.fib_add_two
      rw [Idotengely.D_closed t v h1 (by omega), ite_eq_right (by omega)]; push_cast; ring)
    (by
      intro m v hm h1 h2
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h1' : 2 * Nat.fib (t + 3) ≤ v := h1
      have e4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
      have l := Nat.fib_mono (show t + 2 ≤ t + 3 by omega)
      rw [Idotengely.D_closed t v (by omega) h2, ite_eq_left h1']; push_cast; ring)
    (by rw [Real.logb_inv]; ring)
    (by rw [Real.logb_div two_ne_zero g0.ne', Real.logb_self_eq_one g1]; ring)
  rw [key]
  have gap := Idotengely.two_limits_gap
  have hAB : 2 * logb goldenRatio (√5) - 5 ≤
      2 * logb goldenRatio (√5) - 2 * logb goldenRatio 2 - 2 := by linarith [gap.1, gap.2]
  rw [min_eq_left hAB, max_eq_right hAB]

lemma two_lt_bet {a : ℕ} (ha : 2 ≤ a) : 2 < bet a := by
  have h : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 := Δ_sq a; have h2 := Δ_pos a
  have : 2 < Δ a := by nlinarith
  unfold bet; linarith

/-- **a ≥ 2:** A = 2log_β Δ − c, B = A + 1 − 2log_β 2, c = 2 (Pell), különben 1;
a torlódási értékek halmaza [min(A,B) − 1, max(A,B)]. -/
theorem metallic_cluster {a : ℕ} (ha : 2 ≤ a) {A B : ℝ}
    (hA : A = 2 * logb (bet a) (Δ a) - (if a = 2 then 2 else 1))
    (hB : B = A + 1 - 2 * logb (bet a) 2) :
    {y | MapClusterPt y atTop (fun v : ℕ => (Dn a v : ℝ) - 2 * logb (bet a) v)} =
      Icc (min A B - 1) (max A B) := by
  have ha1 : 1 ≤ a := by omega
  have hu := U_div ha1
  have hw : Tendsto (fun m => ((2 * U a m : ℕ) : ℝ) / bet a ^ m) atTop (𝓝 ((Δ a)⁻¹ * 2)) := by
    refine (tendsto_congr fun m => ?_).mp (hu.mul_const 2)
    push_cast; ring
  have closed : ∀ m v, 2 ≤ m → U a m ≤ v → v < U a (m + 1) →
      (Dn a v : ℝ) = 2 * m + -(if a = 2 then 2 else 1) + (if 2 * U a m ≤ v then 1 else 0) := by
    intro m v hm h1 h2
    by_cases h : a = 2
    · subst h
      have := Dn_closed_pell hm h1 h2
      have h' : (Dn 2 v : ℝ) + 2 = 2 * m + (if 2 * U 2 m ≤ v then 1 else 0) := by
        exact_mod_cast this
      rw [ite_eq_left rfl]; linarith
    · have := Dn_closed_ge3 (by omega : 3 ≤ a) (by omega) h1 h2
      have h' : (Dn a v : ℝ) + 1 = 2 * m + (if 2 * U a m ≤ v then 1 else 0) := by
        exact_mod_cast this
      rw [ite_eq_right h]; linarith
  refine cluster_set (κ := (Δ a)⁻¹) (τ := 2) (K := -(if a = 2 then 2 else 1)) (u := U a)
    (w := fun m => 2 * U a m) (m0 := 2) (bet_gt_one ha1) (inv_pos.mpr (Δ_pos a)) one_lt_two
    (two_lt_bet ha) hu hw ?_ ?_ (by rw [hA, Real.logb_inv]; ring) hB
  · intro m v hm h1 h2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have l := two_U_le ha (n + 1)
    rw [closed _ v hm h1 (lt_of_lt_of_le h2 l), ite_eq_right (not_le.mpr h2), add_zero]
  · intro m v hm h1 h2
    have h1' : 2 * U a m ≤ v := h1
    rw [closed _ v hm (by omega) h2, ite_eq_left h1']

/-! ### A logaritmikus lemaradás és a megfordítás -/

/-- Korlátos maradékból a hányados határértéke. -/
lemma lim_of_bdd {D : ℕ → ℝ} {β C : ℝ} (hβ : 1 < β)
    (h : ∀ᶠ v : ℕ in atTop, |D v - 2 * logb β v| ≤ C) :
    Tendsto (fun v : ℕ => D v / Real.log v) atTop (𝓝 (2 / Real.log β)) := by
  have hl := Real.log_pos hβ
  have h0 : Tendsto (fun v : ℕ => C / Real.log v) atTop (𝓝 0) :=
    Idotengely.log_atTop.const_div_atTop C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [h, eventually_ge_atTop 2] with v hv h2
  have hlv : 0 < Real.log v := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
  have e : D v / Real.log v - 2 / Real.log β = (D v - 2 * logb β v) / Real.log v := by
    unfold Real.logb; field_simp
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlv]
  exact div_le_div_of_nonneg_right hv hlv.le

lemma U_le_pow {a : ℕ} (ha : 1 ≤ a) : ∀ n, (U a (n + 1) : ℝ) ≤ bet a ^ n ∧
    (U a (n + 2) : ℝ) ≤ bet a ^ (n + 1)
  | 0 => by
    have h := two_le_Δ a
    have hs := Δ_sq a
    have : (a : ℝ) ≤ Δ a := by nlinarith [Δ_pos a, Nat.cast_nonneg (α := ℝ) a]
    refine ⟨by simp [U], ?_⟩
    simp only [U, bet]; push_cast; linarith
  | n + 1 => by
    obtain ⟨x, y⟩ := U_le_pow ha n
    refine ⟨y, ?_⟩
    have e : (U a (n + 1 + 2) : ℝ) = a * U a (n + 2) + U a (n + 1) := by exact_mod_cast U_rec a (n + 1)
    have p : bet a ^ (n + 1 + 1) = a * bet a ^ (n + 1) + bet a ^ n := by
      linear_combination bet a ^ n * bet_sq a
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    rw [e, p]; nlinarith

lemma pow_le_U {a : ℕ} (ha : 1 ≤ a) : ∀ n, bet a ^ n ≤ U a (n + 2) ∧ bet a ^ (n + 1) ≤ U a (n + 3)
  | 0 => by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hs := bet_sq a
    have hb := bet_gt_one ha
    refine ⟨by simp only [U, pow_zero]; push_cast; linarith, ?_⟩
    simp only [U]; push_cast
    have : bet a ≤ a + 1 := by nlinarith
    nlinarith
  | n + 1 => by
    obtain ⟨x, y⟩ := pow_le_U ha n
    refine ⟨y, ?_⟩
    have e : (U a (n + 1 + 3) : ℝ) = a * U a (n + 3) + U a (n + 2) := by exact_mod_cast U_rec a (n + 2)
    have p : bet a ^ (n + 1 + 1) = a * bet a ^ (n + 1) + bet a ^ n := by
      linear_combination bet a ^ n * bet_sq a
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    rw [e, p]; nlinarith

lemma U_atTop {a : ℕ} (ha : 2 ≤ a) : Tendsto (U a) atTop atTop := (U_strict ha).tendsto_atTop

/-- **Logaritmikus lemaradás a teljes családban:** minden a ≥ 1-re D(a, v)/ln v → 2/ln β. -/
theorem lag_family {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun v : ℕ => (Dn a v : ℝ) / Real.log v) atTop (𝓝 (2 / Real.log (bet a))) := by
  rcases Nat.eq_or_lt_of_le ha with h | h
  · subst h
    simp only [Dn_one, bet_one]
    exact Idotengely.lag_div_log
  · have ha2 : 2 ≤ a := h
    refine lim_of_bdd (C := 4) (bet_gt_one ha) ?_
    filter_upwards [cover (U_atTop ha2) 2] with v hv
    obtain ⟨m, hm, h1, h2⟩ := hv
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hb := bet_gt_one ha
    have hv0 : 0 < v := lt_of_lt_of_le (U_pos ha (n + 1)) h1
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv0
    have l1 : (n : ℝ) ≤ logb (bet a) v := by
      rw [Real.le_logb_iff_rpow_le hb hvR, Real.rpow_natCast]
      exact (pow_le_U ha n).1.trans (by exact_mod_cast h1)
    have l2 : logb (bet a) v < n + 2 := by
      rw [Real.logb_lt_iff_lt_rpow hb hvR]
      have : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      exact lt_of_lt_of_le (by exact_mod_cast h2) (U_le_pow ha (n + 2)).1
    have hD : 2 * n + 2 ≤ Dn a v ∧ Dn a v ≤ 2 * n + 4 := by
      by_cases h3 : a = 2
      · subst h3
        have := Dn_closed_pell hm h1 h2
        split_ifs at this <;> omega
      · have := Dn_closed_ge3 (by omega : 3 ≤ a) (by omega) h1 h2
        split_ifs at this <;> omega
    have d1 : (2 * n + 2 : ℝ) ≤ Dn a v := by exact_mod_cast hD.1
    have d2 : (Dn a v : ℝ) ≤ 2 * n + 4 := by exact_mod_cast hD.2
    rw [abs_le]; constructor <;> linarith

/-- **H(a, v)/v → 1** minden a ≥ 1-re. -/
theorem H_div_family {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun v : ℕ => (Hn a v : ℝ) / v) atTop (𝓝 1) := by
  have h1 : Tendsto (fun v : ℕ => Real.log v / (v : ℝ)) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using this
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((lag_family ha).mul h1)
  rw [mul_zero, sub_zero] at h3
  refine (tendsto_congr' ?_).mp h3
  filter_upwards [eventually_ge_atTop 3] with v hv
  have hlv : Real.log v ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < v))).ne'
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  have e : (Dn a v : ℝ) + Hn a v = v := by exact_mod_cast Hn_add_Dn a v
  field_simp; linarith

/-- **Megfordítás:** a lemaradás üteméből, C = lim D/ln v, a szabály visszaolvasható:
β = exp(2/C) és a = 2·sinh(2/C). -/
theorem recover {a : ℕ} (ha : 1 ≤ a) {C : ℝ}
    (hC : Tendsto (fun v : ℕ => (Dn a v : ℝ) / Real.log v) atTop (𝓝 C)) :
    bet a = Real.exp (2 / C) ∧ (a : ℝ) = 2 * Real.sinh (2 / C) := by
  have e := tendsto_nhds_unique hC (lag_family ha)
  have hl := Real.log_pos (bet_gt_one ha)
  have h2 : 2 / C = Real.log (bet a) := by rw [e]; field_simp
  have hb : bet a = Real.exp (2 / C) := by rw [h2, Real.exp_log (bet_pos a)]
  refine ⟨hb, ?_⟩
  rw [Real.sinh_eq, Real.exp_neg, ← hb]
  have := a_of_bet a; linarith

/-- **Az ütem egyértelműen meghatározza a család tagját.** -/
theorem rate_injective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ}
    (hA : Tendsto (fun v : ℕ => (Dn a v : ℝ) / Real.log v) atTop (𝓝 C))
    (hB : Tendsto (fun v : ℕ => (Dn b v : ℝ) / Real.log v) atTop (𝓝 C)) : a = b := by
  have := (recover ha hA).2.trans (recover hb hB).2.symm
  exact_mod_cast this

end IdoCsalad

#print axioms IdoCsalad.cluster_set
#print axioms IdoCsalad.Hn_one
#print axioms IdoCsalad.Dn_closed_ge3
#print axioms IdoCsalad.Dn_closed_pell
#print axioms IdoCsalad.fib_cluster
#print axioms IdoCsalad.metallic_cluster
#print axioms IdoCsalad.lag_family
#print axioms IdoCsalad.H_div_family
#print axioms IdoCsalad.recover
#print axioms IdoCsalad.rate_injective
