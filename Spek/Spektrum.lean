/-
  Spektrum.lean
  Hányszor fordul elő egy-egy sajátérték a Fibonacci-történetek szintjein, és miért φ az átlag.

  Az `EgyASorrendbol` rendezésén (egyesek és kettesek sorai) N = Fel·Le: egyet le, egyet föl.
    * az n-edik szinten N minden sajátértéke a·m alakú, m ≤ n (a = 1-re m = n - 1 kimarad: d(1) = 0);
    * az a·m sajátérték p(n-m) - p(n-m-1)-szer fordul elő; ker Le dimenziója p(n) - p(n-1);
    * a szint egyenletes keverékében P(N ≥ a·m) = p(n-m)/p(n), és ennek határa λ⁻ᵐ: mértani eloszlás;
    * az átlag véges n-re (F(n+2) - 1)/F(n+1), határa φ (általában 1/(λ - 1)).

  Bemenet, nem tétel: hogy az állapot a szint egyenletes keveréke. Más állapotra más jön ki (`koherens`).
  Fizikai állítás nincs benne.

  A spektrum ismert: R. P. Stanley, Differential posets (1988), 4.1 tétel és 4.2 következmény. Az egyenletes keverék
  eloszlása, a φ-átlag és a lépésvázlat: Dotti (ChatGPT, OpenAI), 2026-12-28 és 29. Formalizálás, a nyomos út
  (`nyom`, `atlag_nyom`) és az általános a: Opus (Claude, Anthropic). Az egy különbség mint kiindulás: Molnár Gábor.
-/
import Spek.EgyASorrendbol

namespace Spektrum

open Sorrend Finsupp Module Filter Topology

variable (K : Type*) [Field K] {a : ℕ}

/-! ### 1. A szintek terei -/

/-- Az n súlyú történetek tere. -/
def H (a n : ℕ) : Submodule K (Ter K a) := supported K K {v | suly v = n}

/-- A szintek elemszáma. -/
def p (a n : ℕ) : ℕ := (szint a n).length

/-- A számláló művelet: egyet le, egyet föl. -/
noncomputable def N (a : ℕ) : End K (Ter K a) := Fel K a * Le K a

lemma N_apply (x : Ter K a) : N K a x = Fel K a (Le K a x) := rfl

lemma H_eq_span (a n : ℕ) : H K a n = Submodule.span K ((fun v => single v (1 : K)) '' {v : Tort a | suly v = n}) :=
  supported_eq_span_single K _

lemma szint_set (a n : ℕ) : {v : Tort a | suly v = n} = ((szint a n).toFinset : Set (Tort a)) := by
  ext v; simp [mem_szint]

instance (a n : ℕ) : FiniteDimensional K (H K a n) := by
  rw [H_eq_span, szint_set]
  exact FiniteDimensional.span_of_finite K ((Finset.finite_toSet _).image _)

instance (a n : ℕ) : Module.Free K (H K a n) := Module.Free.of_divisionRing K (H K a n)

theorem finrank_H (a n : ℕ) : finrank K (H K a n) = p a n := by
  unfold H
  rw [szint_set, (supportedEquivFinsupp (M := K) (R := K) _).finrank_eq, finrank_finsupp_self]
  have h : ∀ s : Finset (Tort a), Fintype.card (s : Set (Tort a)) = s.card := fun s => by simp
  rw [h, List.toFinset_card_of_nodup (szint_nodup n)]; rfl

/-! ### 2. Föl és le a szintek között -/

/-- A felcserélési szabály egy állapoton: Le·Fel = N + a. -/
lemma key (x : Ter K a) : Le K a (Fel K a x) = N K a x + (a : K) • x := by
  have := congrArg (fun T => T x) (felcsereles K a)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self] at this
  rw [N_apply, ← this]; abel

lemma Fel_mem {n : ℕ} {x : Ter K a} (hx : x ∈ H K a n) : Fel K a x ∈ H K a (n + 1) := by
  rw [H_eq_span] at hx
  have : Submodule.span K ((fun v => single v (1 : K)) '' {v : Tort a | suly v = n}) ≤ (H K a (n + 1)).comap (Fel K a) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe, Fel_single]
    rw [H, mem_supported']
    intro y hy
    rw [fel_apply, ite_eq_right]
    intro h; exact hy (by have := alatt_suly h; simp only [Set.mem_ofPred_eq] at hv ⊢; omega)
  exact this hx

lemma Le_mem {n : ℕ} {x : Ter K a} (hx : x ∈ H K a (n + 1)) : Le K a x ∈ H K a n := by
  rw [H_eq_span] at hx
  have : Submodule.span K ((fun v => single v (1 : K)) '' {v : Tort a | suly v = n + 1}) ≤ (H K a n).comap (Le K a) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe, Le_single]
    rw [H, mem_supported']
    intro y hy
    rw [le_apply, ite_eq_right]
    intro h; exact hy (by have := alatt_suly h; simp only [Set.mem_ofPred_eq] at hv ⊢; omega)
  exact this hx

lemma Le_zero {x : Ter K a} (hx : x ∈ H K a 0) : Le K a x = 0 := by
  rw [H_eq_span] at hx
  have : Submodule.span K ((fun v => single v (1 : K)) '' {v : Tort a | suly v = 0}) ≤ LinearMap.ker (Le K a) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    match v, hv with
    | [], _ => simp [le]
    | Option.some _ :: _, h => simp [suly] at h
    | none :: _, h => simp [suly] at h
  exact this hx

lemma N_mem {n : ℕ} {x : Ter K a} (hx : x ∈ H K a n) : N K a x ∈ H K a n := by
  cases n with
  | zero => rw [N_apply, Le_zero K hx, map_zero]; exact zero_mem _
  | succ n => exact Fel_mem K (Le_mem K hx)

/-- Fel minden régi történetet változatlanul megőriz: az új lépés alatt pontosan a régi áll. -/
lemma Fel_olvas (i : Fin a) (x : Ter K a) (v : Tort a) : Fel K a x (some i :: v) = x v := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w r =>
    have e : (single w r : Ter K a) = r • single w 1 := by simp
    rw [e, map_smul, Fel_single, _root_.smul_apply, fel_apply]
    have : Alatt w (some i :: v) ↔ w = v := by
      constructor
      · intro h; cases h; rfl
      · rintro rfl; exact .uj i w
    simp only [this, _root_.smul_apply, Finsupp.single_apply, eq_comm (a := v)]

theorem Fel_injektiv (ha : 0 < a) : Function.Injective (Fel K a) := by
  intro x y h
  ext v
  rw [← Fel_olvas K ⟨0, ha⟩ x v, h, Fel_olvas]

theorem Le_raer (ha : 0 < a) {n : ℕ} {y : Ter K a} (hy : y ∈ H K a n) : ∃ x ∈ H K a (n + 1), Le K a x = y := by
  rw [H_eq_span] at hy
  have : Submodule.span K ((fun v => single v (1 : K)) '' {v : Tort a | suly v = n}) ≤ (H K a (n + 1)).map (Le K a) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨single (some ⟨0, ha⟩ :: v) 1, ?_, by simp [le]⟩
    exact single_mem_supported K _ (by simpa [suly] using hv)
  exact this hy

/-! ### 3. A sajátterek -/

/-- Az n-edik szint a·m sajátértékű része. -/
noncomputable def S (a n m : ℕ) : Submodule K (Ter K a) :=
  H K a n ⊓ End.eigenspace (N K a) ((a * m : ℕ) : K)

variable {K}

lemma mem_S {n m : ℕ} {x : Ter K a} : x ∈ S K a n m ↔ x ∈ H K a n ∧ N K a x = ((a * m : ℕ) : K) • x := by
  simp [S]

lemma Fel_S {n m : ℕ} {x : Ter K a} (h : x ∈ S K a n m) : Fel K a x ∈ S K a (n + 1) (m + 1) := by
  rw [mem_S] at *
  refine ⟨Fel_mem K h.1, ?_⟩
  rw [N_apply, key, h.2, ← add_smul, map_smul]
  congr 1; push_cast; ring

lemma Le_S {n m : ℕ} {y : Ter K a} (h : y ∈ S K a (n + 1) (m + 1)) : Le K a y ∈ S K a n m := by
  rw [mem_S] at *
  refine ⟨Le_mem K h.1, ?_⟩
  have e := congrArg (Le K a) h.2
  rw [N_apply, key, map_smul] at e
  rw [← eq_sub_iff_add_eq, ← sub_smul] at e
  rw [e]; congr 1; push_cast; ring

instance (n m : ℕ) : FiniteDimensional K (S K a n m) :=
  Submodule.finiteDimensional_of_le (inf_le_left : S K a n m ≤ H K a n)

variable [CharZero K]

lemma cast_ne (ha : 0 < a) (m : ℕ) : ((a * (m + 1) : ℕ) : K) ≠ 0 := by
  exact_mod_cast (Nat.mul_pos ha m.succ_pos).ne'

/-- **A sajátértékek eltolódnak eggyel:** az új szint a·(m+1) része pontosan a régi a·m rész képe. -/
theorem S_succ (ha : 0 < a) (n m : ℕ) : S K a (n + 1) (m + 1) = (S K a n m).map (Fel K a) := by
  ext y; constructor
  · intro h
    refine ⟨((a * (m + 1) : ℕ) : K)⁻¹ • Le K a y, Submodule.smul_mem _ _ (Le_S h), ?_⟩
    rw [map_smul, ← N_apply, (mem_S.mp h).2, smul_smul, inv_mul_cancel₀ (cast_ne ha m), one_smul]
  · rintro ⟨x, hx, rfl⟩; exact Fel_S hx

/-- **Nincs más sajátérték:** az n-edik szinten a sajátérték a·m, m ≤ n. -/
theorem sajatertek (ha : 0 < a) : ∀ (n : ℕ) {x : Ter K a} {μ : K}, x ∈ H K a n → x ≠ 0 → N K a x = μ • x →
    ∃ m ≤ n, μ = ((a * m : ℕ) : K)
  | 0, x, μ, hx, h0, h => by
      rw [N_apply, Le_zero K hx, map_zero] at h
      exact ⟨0, le_rfl, by simpa using (smul_eq_zero.mp h.symm).resolve_right h0⟩
  | n + 1, x, μ, hx, h0, h => by
      by_cases hl : Le K a x = 0
      · rw [N_apply, hl, map_zero] at h
        exact ⟨0, Nat.zero_le _, by simpa using (smul_eq_zero.mp h.symm).resolve_right h0⟩
      · have e := congrArg (Le K a) h
        rw [N_apply, key, map_smul, ← eq_sub_iff_add_eq, ← sub_smul] at e
        obtain ⟨m, hm, h2⟩ := sajatertek ha n (Le_mem K hx) hl e
        refine ⟨m + 1, by omega, ?_⟩
        rw [sub_eq_iff_eq_add] at h2
        rw [h2]; push_cast; ring

/-- A 0 sajátértékű rész pontosan az, ami alatt nincs semmi: ker Le. -/
theorem S_nulla (ha : 0 < a) (n : ℕ) : S K a n 0 = H K a n ⊓ LinearMap.ker (Le K a) := by
  ext x
  rw [mem_S, Submodule.mem_inf, LinearMap.mem_ker, N_apply]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by simp [h]⟩
  exact Fel_injektiv K ha (by simpa using h)

/-- **A felbontás:** az új szint = a régi szint képe és ker Le együtt. -/
theorem felbontas (ha : 0 < a) (n : ℕ) :
    (H K a n).map (Fel K a) ⊔ S K a (n + 1) 0 = H K a (n + 1) ∧
      Disjoint ((H K a n).map (Fel K a)) (S K a (n + 1) 0) := by
  have inj : ∀ z ∈ H K a n, Le K a (Fel K a z) = 0 → z = 0 := by
    intro z hz h
    by_contra h0
    rw [key, ← eq_neg_iff_add_eq_zero, ← neg_smul] at h
    obtain ⟨m, -, hm⟩ := sajatertek ha n hz h0 h
    have : ((a * (m + 1) : ℕ) : K) = 0 := by push_cast at hm ⊢; rw [mul_add, ← hm]; ring
    exact cast_ne ha m this
  constructor
  · apply le_antisymm
    · refine sup_le ?_ inf_le_left
      rintro _ ⟨x, hx, rfl⟩; exact Fel_mem K hx
    · intro x hx
      let T : H K a n →ₗ[K] H K a n := (Le K a * Fel K a).restrict fun z hz => Le_mem K (Fel_mem K hz)
      have hT : Function.Injective T := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        exact Subtype.ext (inj z z.2 (congrArg Subtype.val hz))
      have hs := (LinearMap.injective_iff_surjective (K := K) (V := H K a n) (f := T)).mp hT
      obtain ⟨z, hz⟩ := hs ⟨Le K a x, Le_mem K hx⟩
      have hz' : Le K a (Fel K a z) = Le K a x := congrArg Subtype.val hz
      refine Submodule.mem_sup.mpr ⟨Fel K a z, ⟨z, z.2, rfl⟩, x - Fel K a z, ?_, by abel⟩
      rw [S_nulla ha]
      exact ⟨Submodule.sub_mem _ hx (Fel_mem K z.2), by simp [hz']⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨z, hz, rfl⟩ h
    rw [S_nulla ha] at h
    rw [inj z hz h.2, map_zero]

/-- **Az egész szint a sajátterek összege** (a sajátterek függetlenek: `Module.End.eigenspaces_iSupIndep`). -/
theorem osszeg (ha : 0 < a) : ∀ n, ⨆ m, S K a n m = H K a n
  | 0 => by
      refine le_antisymm (iSup_le fun _ => inf_le_left) (le_trans ?_ (le_iSup _ 0))
      intro x hx
      rw [S_nulla ha]; exact ⟨hx, Le_zero K hx⟩
  | n + 1 => by
      refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
      rw [← (felbontas ha n).1, ← osszeg ha n, Submodule.map_iSup]
      refine sup_le (iSup_le fun m => ?_) (le_iSup (fun m => S K a (n + 1) m) 0)
      rw [← S_succ ha]; exact le_iSup (fun m => S K a (n + 1) m) (m + 1)

/-! ### 4. Hányszor fordul elő egy sajátérték -/

lemma p_zero (a : ℕ) : p a 0 = 1 := by simp [p, szint]
lemma p_one (a : ℕ) : p a 1 = a := by simp [p, szint]
lemma p_rec (a n : ℕ) : p a (n + 2) = a * p a (n + 1) + p a n := szint_rec a n
lemma p_fib (n : ℕ) : p 1 n = Nat.fib (n + 1) := szint_fib n

/-- Mennyi új jön: p(n) - p(n-1), és p(-1) = 0. -/
def d (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => p a (n + 1) - p a n

lemma p_mono (ha : 0 < a) : ∀ n, p a n ≤ p a (n + 1)
  | 0 => by rw [p_zero, p_one]; exact ha
  | n + 1 => by rw [p_rec]; nlinarith [Nat.zero_le (p a n), Nat.zero_le (p a (n + 1))]

lemma p_pos (ha : 0 < a) (n : ℕ) : 0 < p a n := by
  induction n with
  | zero => simp [p_zero]
  | succ n ih => exact ih.trans_le (p_mono ha n)

lemma d_add (ha : 0 < a) (n : ℕ) : p a (n + 1) = p a n + d a (n + 1) := by
  have := p_mono ha n; simp only [d]; omega

/-- **ker Le dimenziója:** pontosan annyi, amennyivel az új szint nagyobb a réginél. -/
theorem finrank_mag (ha : 0 < a) : ∀ n, finrank K (S K a n 0) = d a n
  | 0 => by
      have : S K a 0 0 = H K a 0 := by
        rw [S_nulla ha]; exact inf_eq_left.mpr fun x hx => Le_zero K hx
      rw [this, finrank_H, p_zero]; rfl
  | n + 1 => by
      have h := Submodule.finrank_sup_add_finrank_inf_eq ((H K a n).map (Fel K a)) (S K a (n + 1) 0)
      rw [(felbontas ha n).1, (felbontas ha n).2.eq_bot, finrank_bot, finrank_H,
        ← (Submodule.equivMapOfInjective _ (Fel_injektiv K ha) (H K a n)).finrank_eq, finrank_H] at h
      have := d_add ha n; omega

/-- **Főtétel (Stanley 4.1 ezen a rendezésen).** Az a·m sajátérték az n-edik szinten d(n-m)-szer fordul elő. -/
theorem tobbszoros (ha : 0 < a) : ∀ n m, m ≤ n → finrank K (S K a n m) = d a (n - m)
  | n, 0, _ => finrank_mag ha n
  | 0, m + 1, h => by omega
  | n + 1, m + 1, h => by
      rw [S_succ ha, ← (Submodule.equivMapOfInjective _ (Fel_injektiv K ha) _).finrank_eq,
        tobbszoros ha n m (by omega)]
      congr 1; omega

/-- A Fibonacci-szabálynál d = 1, 0, 1, 1, 2, 3, 5, … -/
theorem d_fib (n : ℕ) : d 1 (n + 2) = Nat.fib (n + 1) := by
  simp only [d, p_fib]
  rw [Nat.fib_add_two (n := n + 1)]; omega

/-! ### 5. A nyom: az átlag a sajátterek nélkül is -/

variable (K) in
/-- N az n-edik szinten. -/
noncomputable def Nn (a n : ℕ) : End K (H K a n) := (N K a).restrict fun _ hx => N_mem K hx

variable (K) in
omit [CharZero K] in
/-- **Tr N az n-edik szinten:** a·(p(0) + … + p(n-1)). -/
theorem nyom (a : ℕ) : ∀ n, LinearMap.trace K _ (Nn K a n) = ((a * ∑ i ∈ Finset.range n, p a i : ℕ) : K)
  | 0 => by
      have : Nn K a 0 = 0 := by
        ext x : 1; apply Subtype.ext
        change N K a x = 0
        rw [N_apply, Le_zero K x.2, map_zero]
      simp [this]
  | n + 1 => by
      let U : H K a n →ₗ[K] H K a (n + 1) := (Fel K a).restrict fun _ hx => Fel_mem K hx
      let D : H K a (n + 1) →ₗ[K] H K a n := (Le K a).restrict fun _ hx => Le_mem K hx
      have h1 : Nn K a (n + 1) = U ∘ₗ D := rfl
      have h2 : D ∘ₗ U = Nn K a n + (a : K) • LinearMap.id := by
        ext x : 1; apply Subtype.ext
        exact key K (x : Ter K a)
      have h3 := LinearMap.trace_comp_comm' (R := K) (M := H K a (n + 1)) (N := H K a n) D U
      have h4 : LinearMap.trace K (H K a n) LinearMap.id = (finrank K (H K a n) : K) := LinearMap.trace_id K (H K a n)
      rw [h1, h3, h2, map_add, map_smul, h4, finrank_H, nyom a n,
        Finset.sum_range_succ]
      push_cast; simp only [smul_eq_mul]; ring

/-! ### 6. Az egyenletes keverék eloszlása -/

/-- Az n-edik szint egyenletes keverékében (ρ = I/p(n)) az a·m sajátérték valószínűsége. -/
noncomputable def Pr (a n m : ℕ) : ℝ := finrank ℂ (S ℂ a n m) / finrank ℂ (H ℂ a n)

theorem Pr_eq (ha : 0 < a) {n m : ℕ} (h : m ≤ n) : Pr a n m = d a (n - m) / p a n := by
  rw [Pr, tobbszoros ha n m h, finrank_H]

/-- m > n nem fordul elő. -/
theorem Pr_nulla (ha : 0 < a) {n m : ℕ} (h : n < m) : Pr a n m = 0 := by
  have : S ℂ a n m = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra h0
    obtain ⟨hx1, hx2⟩ := mem_S.mp hx
    obtain ⟨k, hk, e⟩ := sajatertek ha n hx1 h0 hx2
    have := Nat.eq_of_mul_eq_mul_left ha (Nat.cast_injective e)
    omega
  simp [Pr, this]

/-- A teleszkóp: az újak összege a szint. -/
lemma d_osszeg (ha : 0 < a) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), d a i = p a n := by
  induction n with
  | zero => simp [d, p_zero]
  | succ n ih => rw [Finset.sum_range_succ, ih, d_add ha]

lemma d_osszeg' (ha : 0 < a) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), d a (n - i) = p a n := by
  rw [← d_osszeg ha n, ← Finset.sum_range_reflect (d a) (n + 1)]
  exact Finset.sum_congr rfl fun i _ => by congr 1

/-- **A farok:** P(N ≥ m) = p(n-m)/p(n). -/
theorem farok (ha : 0 < a) {n m : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range (n - m + 1), Pr a n (m + i) = p a (n - m) / p a n := by
  rw [← d_osszeg' ha (n - m), Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Pr_eq ha (by omega), show n - (m + i) = n - m - i by omega]

/-- A valószínűségek összege 1. -/
theorem Pr_osszeg (ha : 0 < a) (n : ℕ) : ∑ m ∈ Finset.range (n + 1), Pr a n m = 1 := by
  have h := farok ha (Nat.zero_le n)
  simp only [Nat.sub_zero, zero_add] at h
  rw [h, div_self]; exact_mod_cast (p_pos ha n).ne'

/-- Az átlag: N/a várható értéke. -/
noncomputable def atlag (a n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), m * Pr a n m

lemma md_osszeg (ha : 0 < a) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), m * d a (n - m) = ∑ i ∈ Finset.range n, p a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ (p a), ← ih]
    simp only [Nat.add_sub_add_right, zero_mul, add_zero, add_mul, one_mul, Finset.sum_add_distrib, d_osszeg' ha]

lemma p_osszeg (a n : ℕ) : a * ∑ i ∈ Finset.range (n + 1), p a i + 1 = p a (n + 1) + p a n := by
  induction n with
  | zero => simp [p_zero, p_one]
  | succ n ih => rw [Finset.sum_range_succ, mul_add, p_rec]; omega

theorem atlag_eq (ha : 0 < a) (n : ℕ) : atlag a n = (∑ i ∈ Finset.range n, p a i : ℕ) / p a n := by
  rw [← md_osszeg ha, atlag, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [Pr_eq ha (by omega)]; push_cast; ring

/-- Ugyanez a nyomból: E[N/a] = Tr(N)/(a·p(n)), a sajátterek ismerete nélkül. -/
theorem atlag_nyom (ha : 0 < a) (n : ℕ) :
    ((atlag a n : ℝ) : ℂ) = LinearMap.trace ℂ _ (Nn ℂ a n) / (a * finrank ℂ (H ℂ a n)) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [atlag_eq ha, nyom, finrank_H]
  push_cast
  rw [mul_div_mul_left _ _ this]

/-- Zárt alak minden szabályra. -/
theorem atlag_zart (ha : 0 < a) (n : ℕ) :
    atlag a (n + 1) = ((p a (n + 1) : ℝ) + p a n - 1) / (a * p a (n + 1)) := by
  have h : (a : ℝ) * (∑ i ∈ Finset.range (n + 1), p a i : ℕ) + 1 = p a (n + 1) + p a n := by
    exact_mod_cast p_osszeg a n
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [atlag_eq ha, ← h, add_sub_cancel_right, mul_div_mul_left _ _ this]

/-- **Fibonacci, véges n:** E_n[N] = (F(n+2) - 1)/F(n+1). -/
theorem atlag_fib (n : ℕ) : atlag 1 n = ((Nat.fib (n + 2) : ℝ) - 1) / Nat.fib (n + 1) := by
  cases n with
  | zero => simp [atlag, Nat.fib]
  | succ n =>
    rw [atlag_zart one_pos, p_fib, p_fib, Nat.fib_add_two (n := n + 1)]
    push_cast; ring_nf

/-! ### 7. A határ -/

/-- A szabály növekedési aránya: λ² = aλ + 1. -/
noncomputable def lam (a : ℕ) : ℝ := (a + √((a : ℝ) ^ 2 + 4)) / 2

lemma lam_sq (a : ℕ) : lam a ^ 2 = a * lam a + 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ (a : ℝ) ^ 2 + 4 by positivity)
  unfold lam; nlinarith

lemma one_lt_lam (ha : 0 < a) : 1 < lam a := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have : (1 : ℝ) < √((a : ℝ) ^ 2 + 4) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  unfold lam; linarith

lemma lam_fib : lam 1 = Real.goldenRatio := by
  unfold lam Real.goldenRatio; norm_num

lemma p_lam (ha : 0 < a) : ∀ n, (p a (n + 1) : ℝ) + (lam a)⁻¹ * p a n = lam a ^ (n + 1)
  | 0 => by
      have h0 : lam a ≠ 0 := by linarith [one_lt_lam ha]
      have := lam_sq a
      rw [p_zero, p_one]; field_simp; push_cast; linarith
  | n + 1 => by
      have h0 : lam a ≠ 0 := by linarith [one_lt_lam ha]
      have h := lam_sq a
      have hi : (a : ℝ) + (lam a)⁻¹ = lam a := by field_simp; linarith
      rw [pow_succ, ← p_lam ha n, p_rec]; push_cast
      calc _ = ((a : ℝ) + (lam a)⁻¹) * p a (n + 1) + p a n := by ring
        _ = _ := by rw [hi]; field_simp

/-- A határsűrűség: p(n)/λⁿ. -/
lemma p_lim (ha : 0 < a) :
    Tendsto (fun n => (p a n : ℝ) / lam a ^ n) atTop (𝓝 (1 / (1 + (lam a)⁻¹ ^ 2))) := by
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  set q : ℝ := -(lam a)⁻¹ ^ 2 with hq
  set c : ℝ := 1 / (1 + (lam a)⁻¹ ^ 2) with hc
  have hc1 : c = 1 + q * c := by rw [hc, hq]; field_simp; ring
  have cl : ∀ n, (p a n : ℝ) / lam a ^ n = c + q ^ n * (1 - c) := by
    intro n
    induction n with
    | zero => simp [p_zero]
    | succ n ih =>
      have e : (p a (n + 1) : ℝ) / lam a ^ (n + 1) = 1 + q * (p a n / lam a ^ n) := by
        rw [eq_sub_of_add_eq (p_lam ha n), hq]; field_simp; ring
      rw [e, ih, pow_succ]; nlinarith [hc1]
  have hq1 : |q| < 1 := by
    have : (lam a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have : 0 < (lam a)⁻¹ := by positivity
    rw [hq, abs_neg, abs_of_pos (by positivity)]; nlinarith
  have := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq1).mul_const (1 - c)).const_add c
  simp only [zero_mul, add_zero] at this
  exact this.congr fun n => (cl n).symm

/-- **A farok határa:** p(n-m)/p(n) → λ⁻ᵐ. -/
theorem farok_lim (ha : 0 < a) (m : ℕ) :
    Tendsto (fun n => (p a (n - m) : ℝ) / p a n) atTop (𝓝 ((lam a)⁻¹ ^ m)) := by
  rw [← tendsto_add_atTop_iff_nat m]
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  have hc : (1 : ℝ) / (1 + (lam a)⁻¹ ^ 2) ≠ 0 := by positivity
  have L := ((p_lim ha).div ((tendsto_add_atTop_iff_nat m).mpr (p_lim ha)) hc).mul_const ((lam a)⁻¹ ^ m)
  rw [div_self hc, one_mul] at L
  refine L.congr fun k => ?_
  have hp : (p a (k + m) : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
  simp only [Pi.div_apply, Nat.add_sub_cancel]
  rw [pow_add, inv_pow]; field_simp

/-- **A határeloszlás mértani:** P(N = m) → (1 - λ⁻¹)·λ⁻ᵐ. -/
theorem Pr_lim (ha : 0 < a) (m : ℕ) :
    Tendsto (fun n => Pr a n m) atTop (𝓝 ((1 - (lam a)⁻¹) * (lam a)⁻¹ ^ m)) := by
  have L := (farok_lim ha m).sub (farok_lim ha (m + 1))
  rw [show (1 - (lam a)⁻¹) * (lam a)⁻¹ ^ m = (lam a)⁻¹ ^ m - (lam a)⁻¹ ^ (m + 1) by ring]
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Pr_eq ha (by omega), show m + 1 + k - m = k + 1 by omega, show m + 1 + k - (m + 1) = k by omega, d_add ha k]
  push_cast; ring

/-- Ugyanez hőmérsékleti alakban: η = ln λ, P(N = m) → (1 - e^(-η))·e^(-ηm). -/
theorem Pr_lim_boltzmann (ha : 0 < a) (m : ℕ) :
    Tendsto (fun n => Pr a n m) atTop
      (𝓝 ((1 - Real.exp (-Real.log (lam a))) * Real.exp (-(Real.log (lam a) * m)))) := by
  have h0 : 0 < lam a := by linarith [one_lt_lam ha]
  have := Pr_lim ha m
  rwa [Real.exp_neg, Real.exp_neg, Real.exp_log h0, mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log h0,
    ← inv_pow]

/-- **Az átlag határa minden szabályra:** 1/(λ - 1). -/
theorem atlag_lim (ha : 0 < a) : Tendsto (atlag a) atTop (𝓝 (1 / (lam a - 1))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := one_lt_lam ha
  have h0 : lam a ≠ 0 := by linarith
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : (1 : ℝ) / (1 + (lam a)⁻¹ ^ 2) ≠ 0 := by positivity
  have l1 := (tendsto_add_atTop_iff_nat 1).mpr (farok_lim ha 1)
  have l2 : Tendsto (fun n => 1 / (p a (n + 1) : ℝ)) atTop (𝓝 0) := by
    have hi : |(lam a)⁻¹| < 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ h1
    have L := ((p_lim ha).inv₀ hc).mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hi)
    rw [mul_zero] at L
    refine ((tendsto_add_atTop_iff_nat 1).mpr L).congr fun n => ?_
    have hp : (p a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
    rw [inv_pow]; field_simp
  have L := ((l1.const_add 1).sub l2).div_const (a : ℝ)
  have v : (1 + (lam a)⁻¹ ^ 1 - 0) / (a : ℝ) = 1 / (lam a - 1) := by
    have h2 : lam a - 1 ≠ 0 := by linarith
    have := lam_sq a
    field_simp; nlinarith
  rw [v] at L
  refine L.congr fun n => ?_
  have hp : (p a (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (p_pos ha _).ne'
  rw [atlag_zart ha]; simp only [Nat.add_sub_cancel]; field_simp

/-- **A Fibonacci-szabálynál az átlag maga a φ.** -/
theorem atlag_phi : Tendsto (atlag 1) atTop (𝓝 Real.goldenRatio) := by
  have h := atlag_lim one_pos
  rw [lam_fib] at h
  have e : 1 / (Real.goldenRatio - 1) = Real.goldenRatio := by
    have h1 := Real.one_lt_goldenRatio
    have h2 : Real.goldenRatio - 1 ≠ 0 := by linarith
    have := Real.goldenRatio_sq
    rw [div_eq_iff h2]; linarith
  rwa [e] at h

/-- **Az állapot választása számít.** Ugyanazon a szinten az összes út összege, Fel^n(üres), nem kevert:
N-nek sajátállapota, a·n sajátértékkel. A φ-átlag az egyenletes keveréké. -/
theorem koherens (a n : ℕ) :
    N K a ((Fel K a ^ n) (single [] 1)) = ((a * n : ℕ) : K) • (Fel K a ^ n) (single [] 1) := by
  cases n with
  | zero => simp [N_apply, le]
  | succ n => rw [N_apply, le_fel_pow, map_smul, ← mul_apply_eq_comp, ← pow_succ']

end Spektrum

#print axioms Spektrum.finrank_H
#print axioms Spektrum.Fel_injektiv
#print axioms Spektrum.Le_raer
#print axioms Spektrum.S_succ
#print axioms Spektrum.sajatertek
#print axioms Spektrum.S_nulla
#print axioms Spektrum.felbontas
#print axioms Spektrum.osszeg
#print axioms Spektrum.finrank_mag
#print axioms Spektrum.tobbszoros
#print axioms Spektrum.d_fib
#print axioms Spektrum.nyom
#print axioms Spektrum.Pr_eq
#print axioms Spektrum.Pr_nulla
#print axioms Spektrum.farok
#print axioms Spektrum.Pr_osszeg
#print axioms Spektrum.atlag_eq
#print axioms Spektrum.atlag_nyom
#print axioms Spektrum.atlag_zart
#print axioms Spektrum.atlag_fib
#print axioms Spektrum.farok_lim
#print axioms Spektrum.Pr_lim
#print axioms Spektrum.Pr_lim_boltzmann
#print axioms Spektrum.atlag_lim
#print axioms Spektrum.atlag_phi
#print axioms Spektrum.koherens
