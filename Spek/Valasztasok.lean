/-
  Valasztasok.lean
  A főegység választásai: melyik következik kényszerűen, és milyen elvből.

  1. EGYENLŐ SÚLY. Elv: a szint történeteiről semmit nem teszünk fel (legnagyobb entrópia). Ebből pontosan az egyenletes
     keverék jön ki (`egyenlo_suly`, `tortenetek_sulya`; operátorokra is: `allapot`).
  2. KOORDINÁTÁK. Elv: egy lépés a négyzetes mennyiségnek csak az előjelét fordíthatja (vagy: két lépés megőrzi). Ebből
     skálától eltekintve egyetlen alak marad, a Cassini-alak (`alak_egy_lepes`, `alak_ket_lepes`). A két fényirány is
     egyértelmű (`fenyiranyok`), és ha a kezdet t = 1, x = 0, akkor t és x is (`koordinatak`).
  3. KEZDŐPÁR. Elv: a kezdésből egész számokkal minden más kezdés kikeverhető. Ez pontosan a |q² − apq − p²| = 1 pároké
     (`mindent_general`), és ezek a 0, 1-ből induló sor szomszédos párjai (`kezdopar`).
     A kéttagú emlékezet és a −1, 0, 1 együtthatók: már megvan (`EgyKulonbseg`, `Minimalitas`, `NevTetel`), itt nem ismételjük.
  4. PILLÉREK. Elv: az első kimaradó szám a lehető legkésőbb jöjjön. Ez NEM mindig a kettőzést adja: a = 2-re a
     háromszorozást, minden más a-ra a kettőzést (`szorzo`). A főegységhez viszont ez nem számít: a pillérek
     logaritmikus üteme minden k ≥ 2 szorzóra ugyanaz, C = 2/ln λ (`utem_barmely_szorzo`).

  Az elvek maguk választások. Hogy a lépés fizikai mozgás, az nem matematikai állítás, itt nincs róla tétel.

  A kérdés és a kérés: Molnár Gábor, 2026-12-29. A tételek és a formalizálás: Opus (Claude, Anthropic). A hetes táblázata
  a `HetesMaximum`-ból jön. Az 1. rész ismert (Shannon, Neumann, Jaynes).
-/
import Spek.KozosVisszafejtes
import Spek.HetesMaximum

namespace Valasztasok

open Real Filter Topology

/-! ### 1. Egyenlő súly: a legnagyobb entrópia -/

section Entropia
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Shannon-entrópia. -/
noncomputable def ent (q : ι → ℝ) : ℝ := ∑ i, negMulLog (q i)

lemma egy_tag {x N : ℝ} (hx : 0 ≤ x) (hN : 0 < N) :
    negMulLog x - x * log N ≤ N⁻¹ - x ∧ (negMulLog x - x * log N = N⁻¹ - x → x = N⁻¹) := by
  rcases hx.eq_or_lt with rfl | hx
  · have : 0 < N⁻¹ := by positivity
    simp only [negMulLog_zero, zero_mul, sub_zero]
    exact ⟨this.le, fun h => h⟩
  · have h0 : 0 < (N * x)⁻¹ := by positivity
    have e : negMulLog x - x * log N = x * log ((N * x)⁻¹) := by
      rw [negMulLog, log_inv, log_mul hN.ne' hx.ne']; ring
    have e2 : N⁻¹ - x = x * ((N * x)⁻¹ - 1) := by field_simp
    rw [e, e2]
    refine ⟨mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h0) hx.le, fun h => ?_⟩
    have h1 := mul_left_cancel₀ hx.ne' h
    by_contra hne
    have : (N * x)⁻¹ ≠ 1 := fun c => hne (by
      rw [inv_eq_one] at c
      exact eq_inv_of_mul_eq_one_right c)
    exact absurd h1 (log_lt_sub_one_of_pos h0 this).ne

/-- **Egyenlő súly:** az entrópia legfeljebb ln(az elemek száma), és pontosan az egyenletes eloszlásnál ennyi. -/
theorem egyenlo_suly {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    ent q ≤ log (Fintype.card ι) ∧ (ent q = log (Fintype.card ι) ↔ ∀ i, q i = (Fintype.card ι : ℝ)⁻¹) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have k := fun i => egy_tag (h0 i) hN
  have s1 : ∑ i, (negMulLog (q i) - q i * log (Fintype.card ι)) = ent q - log (Fintype.card ι) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, ent]
  have s2 : ∑ i, ((Fintype.card ι : ℝ)⁻¹ - q i) = 0 := by
    rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne', sub_self]
  have le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (k i).1
  rw [s1, s2] at le
  refine ⟨by linarith, fun h i => ?_, fun h => ?_⟩
  · have e : ∑ i, (negMulLog (q i) - q i * log (Fintype.card ι)) = ∑ i, ((Fintype.card ι : ℝ)⁻¹ - q i) := by
      rw [s1, s2, h, sub_self]
    exact (k i).2 ((Finset.sum_eq_sum_iff_of_le fun i _ => (k i).1).mp e i (Finset.mem_univ i))
  · rw [ent, Finset.sum_congr rfl fun i _ => by rw [h i], Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      negMulLog, log_inv]
    field_simp

end Entropia

open Sorrend Spektrum in
/-- **A szint történeteire:** az a szabály n-edik szintjén a legnagyobb entrópiájú súlyozás az egyenletes, 1/p(n). -/
theorem tortenetek_sulya {a : ℕ} (ha : 0 < a) (n : ℕ) {q : {v // v ∈ szint a n} → ℝ} (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∑ i, q i = 1) :
    ent q ≤ log (p a n) ∧ (ent q = log (p a n) ↔ ∀ i, q i = (p a n : ℝ)⁻¹) := by
  have c : Fintype.card {v // v ∈ szint a n} = p a n := by
    classical
    rw [Fintype.card_of_subtype (szint a n).toFinset (fun x => List.mem_toFinset), List.toFinset_card_of_nodup (szint_nodup n)]
    rfl
  have : Nonempty {v // v ∈ szint a n} := by
    rw [← Fintype.card_pos_iff, c]; exact p_pos ha n
  have := egyenlo_suly h0 h1
  rwa [c] at this

open scoped ComplexOrder in
/-- **Kvantumállapotra is:** egy ρ állapot (pozitív, nyoma 1) sajátértékeinek entrópiája legfeljebb ln N, és pontosan
a ρ = 1/N állapotnál ennyi. Nem kell hozzá a történetek bázisát kitüntetni. -/
theorem allapot {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) :
    ent hρ.isHermitian.eigenvalues ≤ log (Fintype.card n) ∧
      (ent hρ.isHermitian.eigenvalues = log (Fintype.card n) ↔ ρ = (Fintype.card n : ℂ)⁻¹ • 1) := by
  have s : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [h1] at this
    have := congrArg Complex.re this
    simpa using this.symm
  obtain ⟨k1, k2⟩ := egyenlo_suly (fun i => hρ.eigenvalues_nonneg i) s
  refine ⟨k1, k2.trans ⟨fun h => ?_, fun h i => ?_⟩⟩
  · have sp := hρ.isHermitian.spectral_theorem
    have d : (Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) : Matrix n n ℂ)
        = (Fintype.card n : ℂ)⁻¹ • 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [h i]
      · simp [hij]
    rw [d] at sp
    simpa using sp
  · have v := hρ.isHermitian.mulVec_eigenvectorBasis i
    have ne : (hρ.isHermitian.eigenvectorBasis i : EuclideanSpace ℂ n) ≠ 0 :=
      hρ.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    generalize hρ.isHermitian.eigenvectorBasis i = w at v ne
    generalize hρ.isHermitian.eigenvalues i = e at v ⊢
    rw [h] at v
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! c; exact ne (by ext j; simpa using c j)
    have := congrFun v j
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at this
    have e' := mul_right_cancel₀ hj this
    have : ((e : ℝ) : ℂ) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; exact e'.symm
    exact_mod_cast this

/-! ### 2. Koordináták: a megmaradó alak és a két fényirány -/

/-- Négyzetes alak a (következő, mostani) páron. -/
def Q (α β γ x y : ℝ) : ℝ := α * x ^ 2 + β * x * y + γ * y ^ 2

/-- **Egy lépés:** ha a lépés, (x, y) ↦ (ax + y, x), csak az előjelet fordítja, az alak a Cassini-alak egy többszöröse. -/
theorem alak_egy_lepes (a α β γ : ℝ) :
    (∀ x y, Q α β γ (a * x + y) x = -Q α β γ x y) ↔ β = -a * α ∧ γ = -α := by
  constructor
  · intro h
    have h1 := h 0 1; have h2 := h 1 0; have h3 := h 1 1
    simp only [Q] at h1 h2 h3
    have g : γ = -α := by linarith
    subst g
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩ x y; simp only [Q]; ring

/-- Olyan nem nulla alak nincs, amelyet egyetlen lépés változatlanul hagy (a ≠ 0). -/
theorem nincs_valtozatlan {a : ℝ} (ha : a ≠ 0) {α β γ : ℝ}
    (h : ∀ x y, Q α β γ (a * x + y) x = Q α β γ x y) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h1 := h 0 1; have h2 := h 1 0; have h3 := h 1 1
  simp only [Q] at h1 h2 h3
  have g : γ = α := by linarith
  subst g
  have e : a * γ = 0 := by linarith
  have g0 : γ = 0 := (mul_eq_zero.mp e).resolve_left ha
  subst g0
  have e2 : a * β = 0 := by linarith
  exact ⟨rfl, (mul_eq_zero.mp e2).resolve_left ha, rfl⟩

/-- **Két lépés:** már az is elég, hogy két lépés megőrizze: ugyanaz az egy alak marad (a ≠ 0). -/
theorem alak_ket_lepes {a : ℝ} (ha : a ≠ 0) (α β γ : ℝ) :
    (∀ x y, Q α β γ (a * (a * x + y) + x) (a * x + y) = Q α β γ x y) ↔ β = -a * α ∧ γ = -α := by
  constructor
  · intro h
    have h1 := h 0 1; have h2 := h 1 0; have h3 := h 1 1
    simp only [Q] at h1 h2 h3
    have e : a * (a * α + β) = 0 := by linarith
    have b : β = -a * α := by linarith [(mul_eq_zero.mp e).resolve_left ha]
    subst b
    have e2 : a * (γ + α) = 0 := by linarith
    exact ⟨rfl, by linarith [(mul_eq_zero.mp e2).resolve_left ha]⟩
  · rintro ⟨rfl, rfl⟩ x y; simp only [Q]; ring

/-- **A két fényirány:** ha egy lineáris koordinátát a lépés csak szoroz (μ-vel), akkor μ a szabály egyik gyöke, és a
koordináta skálától eltekintve μx + y. -/
theorem fenyiranyok {a c d μ : ℝ} (hn : c ≠ 0 ∨ d ≠ 0) (h : ∀ x y, c * (a * x + y) + d * x = μ * (c * x + d * y)) :
    μ ^ 2 = a * μ + 1 ∧ d ≠ 0 ∧ ∀ x y, c * x + d * y = d * (μ * x + y) := by
  have h1 := h 0 1; have h2 := h 1 0
  have e : c = μ * d := by linarith
  subst e
  have hd : d ≠ 0 := by
    rcases hn with k | k
    · exact fun z => k (by rw [z, mul_zero])
    · exact k
  refine ⟨mul_left_cancel₀ hd (by linarith), hd, fun x y => by ring⟩

open IdoCsalad Spektrum Visszafejtes in
/-- **A koordináták:** legyen u és v lineáris, a lépés u-t λ-val, v-t −1/λ-val szorozza, és a kezdetnél (egy elem, előtte
semmi) legyen u = v = 1, vagyis t = 1, x = 0. Ekkor u = t + x és v = t − x minden lépésben a főegység koordinátái. -/
theorem koordinatak {a : ℕ} {c d c' d' : ℝ}
    (hu : ∀ x y, c * (a * x + y) + d * x = lam a * (c * x + d * y))
    (hv : ∀ x y, c' * (a * x + y) + d' * x = -(lam a)⁻¹ * (c' * x + d' * y))
    (hu1 : c * 1 + d * 0 = 1) (hv1 : c' * 1 + d' * 0 = 1) (n : ℕ) :
    c * U a (n + 1) + d * U a n = tt a n + xx a n ∧ c' * U a (n + 1) + d' * U a n = tt a n - xx a n := by
  obtain ⟨f1, f2⟩ := feny a n
  rw [f1, f2]
  have key : ∀ {c d μ : ℝ}, (∀ x y, c * (a * x + y) + d * x = μ * (c * x + d * y)) → c * 1 + d * 0 = 1 →
      ∀ n, c * U a (n + 1) + d * U a n = μ ^ n := by
    intro c d μ h h1 n
    induction n with
    | zero => simpa [U] using h1
    | succ n ih =>
      rw [pow_succ', ← ih, ← h, U_rec]; push_cast; ring
  exact ⟨key hu hu1 n, key hv hv1 n⟩

/-! ### 3. A kezdőpár -/

/-- **Mindent előállít:** a (p, q) és a következő (q, aq + p) pár egész együtthatókkal pontosan akkor kever ki minden
párt, ha |q² − apq − p²| = 1. -/
theorem mindent_general (a p q : ℤ) :
    (∀ x y : ℤ, ∃ m n : ℤ, x = m * p + n * q ∧ y = m * q + n * (a * q + p)) ↔ |q ^ 2 - a * p * q - p ^ 2| = 1 := by
  constructor
  · intro h
    obtain ⟨m, n, h1, h2⟩ := h 1 0
    obtain ⟨r, s, h3, h4⟩ := h 0 1
    have : (m * s - n * r) * (q ^ 2 - a * p * q - p ^ 2) = -1 := by
      linear_combination (r * q + s * (a * q + p)) * h1 - (r * p + s * q) * h2 + h4
    have u : IsUnit (q ^ 2 - a * p * q - p ^ 2) := IsUnit.of_mul_eq_one (-(m * s - n * r)) (by linarith)
    exact Int.isUnit_iff_abs_eq.mp u
  · intro h x y
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with e | e
    · exact ⟨-(x * (a * q + p) - y * q), -(y * p - x * q), by linear_combination (-x) * e, by linear_combination (-y) * e⟩
    · exact ⟨x * (a * q + p) - y * q, y * p - x * q, by linear_combination x * e, by linear_combination y * e⟩

open IdoCsalad in
/-- **A kezdőpár:** a nem negatív, mindent előállító kezdőpárok pontosan a 0, 1-ből induló sor szomszédos párjai, és még
az (1, 0), amelyből egy lépés a (0, 1). -/
theorem kezdopar {a : ℕ} (ha : 1 ≤ a) (p q : ℕ) :
    |(q : ℤ) ^ 2 - a * p * q - (p : ℤ) ^ 2| = 1 ↔ (p = 1 ∧ q = 0) ∨ ∃ n, p = U a n ∧ q = U a (n + 1) := by
  constructor
  · induction hs : p + q using Nat.strong_induction_on generalizing p q with
    | _ s ih =>
      intro h
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · right
        refine ⟨0, rfl, ?_⟩
        have : (q : ℤ) ^ 2 = 1 := by simpa using h
        have : q ^ 2 = 1 := by exact_mod_cast this
        show q = 1
        exact (Nat.pow_eq_one.mp this).resolve_right (by norm_num)
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · left
        have : (p : ℤ) ^ 2 = 1 := by simpa using h
        have : p ^ 2 = 1 := by exact_mod_cast this
        exact ⟨(Nat.pow_eq_one.mp this).resolve_right (by norm_num), rfl⟩
      · right
        have hle : a * p ≤ q := by
          by_contra! c
          have c' : (q : ℤ) + 1 ≤ a * p := by exact_mod_cast c
          have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
          have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
          have := (abs_le.mp h.le).1
          nlinarith
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
        have hap : p ≤ a * p := Nat.le_mul_of_pos_left _ ha
        have hr : |(p : ℤ) ^ 2 - a * r * p - (r : ℤ) ^ 2| = 1 := by
          rw [← h, ← abs_neg]; congr 1; push_cast; ring
        rcases ih (r + p) (by omega) r p rfl hr with ⟨-, h0⟩ | ⟨n, h1, h2⟩
        · omega
        · exact ⟨n + 1, h2, by rw [U_rec, ← h1, ← h2]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
    · simp
    · induction n with
      | zero => simp [U]
      | succ n ih =>
        rw [← ih, ← abs_neg, U_rec]; congr 1; push_cast; ring

/-! ### 4. A pillérek -/

/-- **A kettőzés nem mindig a legjobb:** az a szabályhoz az a k szorzó adja a legkésőbbi első kimaradó számot, amelyik
a = 2-re 3, minden más a-ra 2. -/
theorem szorzo {a k : ℕ} (_ha : 1 ≤ a) (hk : 1 ≤ k) :
    (∀ k', 1 ≤ k' → HetesMaximum.elso a k' ≤ HetesMaximum.elso a k) ↔ k = if a = 2 then 3 else 2 := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
    unfold HetesMaximum.elso at h2 h3
    split_ifs at h2 h3 ⊢ <;> omega
  · rintro rfl k' hk'
    unfold HetesMaximum.elso
    split_ifs <;> omega

/-- Ellenpélda a Pell-szabályra, a valódi pillérekkel: kettőzéssel a 3, háromszorozással a 4 az első kimaradó. -/
theorem pell_ellenpelda :
    HetesMaximum.Elso (HetesMaximum.Piller 2 2) 3 ∧ HetesMaximum.Elso (HetesMaximum.Piller 2 3) 4 :=
  ⟨HetesMaximum.tabla (by norm_num) (by norm_num), HetesMaximum.tabla (by norm_num) (by norm_num)⟩

open IdoCsalad

lemma U_ketszer (a m n : ℕ) : U a (m + n + 1) = U a (m + 1) * U a (n + 1) + U a m * U a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => rw [show m + 1 + 1 = m + 2 by ring, U_rec]; simp [U]; ring
  | more n h1 h2 =>
    rw [show m + (n + 2) + 1 = (m + n + 1) + 2 by ring, U_rec, show m + n + 1 + 1 = m + (n + 1) + 1 by ring, h1, h2,
      show n + 2 + 1 = (n + 1) + 2 by ring, U_rec a (n + 1), U_rec a n]
    ring

lemma U_rel (a : ℕ) : ∀ n, Nat.Coprime (U a n) (U a (n + 1))
  | 0 => by simp [U]
  | n + 1 => by
    rw [U_rec, Nat.coprime_mul_right_add_right]; exact (U_rel a n).symm

lemma U_mono {a : ℕ} (ha : 1 ≤ a) : Monotone (U a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => rw [U_rec]; have := Nat.le_mul_of_pos_left (U a (n + 1)) ha; omega

lemma U_no {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : U a (n + 2) < U a (n + 3) := by
  rw [U_rec a (n + 1)]
  have := Nat.le_mul_of_pos_left (U a (n + 2)) ha
  have := U_pos ha n
  show U a (n + 2) < a * U a (n + 2) + U a (n + 1)
  omega

/-- A két sor alig metszi egymást: ha k·U(n) is a sor tagja (k ≥ 2), akkor U(n) ≤ k. -/
lemma atfedes {a k m n : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) (hn : 1 ≤ n) (h : k * U a n = U a m) : U a n ≤ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have pn := U_pos ha n
  have hlt : n + 1 < m := by
    by_contra! c
    have := U_mono ha c
    nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  -- U(n+1+d+1) = U(d+2)·U(n+1) + U(d+1)·U(n)
  have e : U a (n + 1 + d + 1) = U a (d + 2) * U a (n + 1) + U a (d + 1) * U a n := by
    rw [show n + 1 + d + 1 = (d + 1) + n + 1 by ring, U_ketszer]
  have dv : U a (n + 1) ∣ U a (d + 1) * U a n := by
    have : U a (n + 1) ∣ U a (d + 2) * U a (n + 1) + U a (d + 1) * U a n := by rw [← e, ← h]; exact Dvd.intro_left _ rfl
    exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).mp this
  have dv2 : U a (n + 1) ∣ U a (d + 1) := (U_rel a n).symm.dvd_of_dvd_mul_right dv
  have l1 := Nat.le_of_dvd (U_pos ha d) dv2
  have l2 : U a (d + 2) ≤ k := by
    have : U a (d + 2) * U a (n + 1) ≤ k * U a (n + 1) := by rw [h, e]; omega
    exact Nat.le_of_mul_le_mul_right this pn
  exact l1.trans ((U_mono ha (by omega)).trans l2)

open Classical in
/-- A pillérek száma v-ig, k szorzóval. -/
noncomputable def Dk (a k v : ℕ) : ℕ := ((Finset.Icc 1 v).filter (HetesMaximum.Piller a k)).card

lemma U_ugyanaz (a : ℕ) : ∀ n, HetesMaximum.U a n = U a n ∧ HetesMaximum.U a (n + 1) = U a (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => ⟨(U_ugyanaz a n).2, by
      show a * HetesMaximum.U a (n + 1) + HetesMaximum.U a n = _
      rw [(U_ugyanaz a n).1, (U_ugyanaz a n).2]; rfl⟩

lemma U_vegtelen {a : ℕ} (ha : 1 ≤ a) : ∀ n, n ≤ U a (n + 1)
  | 0 => Nat.zero_le _
  | 1 => U_pos ha 1
  | n + 2 => by
    have h1 : n + 1 ≤ U a (n + 2) := U_vegtelen ha (n + 1)
    have h2 := U_no ha n
    show n + 2 ≤ U a (n + 3); omega

/-- Hol áll meg a sor v alatt. -/
lemma meddig {a k v : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hv : k * a ≤ v) :
    ∃ n, k * U a (n + 2) ≤ v ∧ v < k * U a (n + 3) := by
  classical
  have ex : ∃ n, v < k * U a (n + 3) := ⟨v + 1, by
    have h1 : v + 3 ≤ U a (v + 1 + 3) := U_vegtelen ha (v + 3)
    have h2 := Nat.le_mul_of_pos_left (U a (v + 1 + 3)) hk
    omega⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | n
  · simpa [U] using hv
  · have := Nat.find_min ex (show n < Nat.find ex by omega)
    push Not at this; exact this

lemma Dk_korlat {a k v m j : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) (h1 : U a (m + 2) ≤ v) (h2 : v < U a (m + 3))
    (h3 : k * U a (j + 2) ≤ v) (h4 : v < k * U a (j + 3)) :
    Dk a k v ≤ m + j + 4 ∧ m + j + 1 ≤ Dk a k v + k := by
  classical
  have hv : ∀ i, U a i ≤ v → i ≤ m + 2 := fun i hi => by
    by_contra! c; have := U_mono ha (show m + 3 ≤ i by omega); omega
  have hv' : ∀ i, k * U a i ≤ v → i ≤ j + 2 := fun i hi => by
    by_contra! c; have := Nat.mul_le_mul_left k (U_mono ha (show j + 3 ≤ i by omega)); omega
  have e : ∀ i, HetesMaximum.U a i = U a i := fun i => (U_ugyanaz a i).1
  constructor
  · have : (Finset.Icc 1 v).filter (HetesMaximum.Piller a k) ⊆
        (Finset.Icc 1 (m + 2)).image (U a) ∪ (Finset.Icc 1 (j + 2)).image fun i => k * U a i := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨-, hx⟩, i, hi, h | h⟩ := hx <;> rw [e] at h <;> subst h
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi, hv i hx⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hv' i hx⟩, rfl⟩)
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    have c1 := Finset.card_image_le (s := Finset.Icc 1 (m + 2)) (f := U a)
    have c2 := Finset.card_image_le (s := Finset.Icc 1 (j + 2)) (f := fun i => k * U a i)
    simp only [Nat.card_Icc] at c1 c2; omega
  · have inj : Function.Injective fun i => U a (i + 2) := (strictMono_nat_of_lt_succ fun i => U_no ha i).injective
    set A := (Finset.range (m + 1)).image fun i => U a (i + 2) with hA
    set B := (Finset.range (j + 1)).image fun i => k * U a (i + 2) with hB
    have cA : A.card = m + 1 := by rw [hA, Finset.card_image_of_injective _ inj, Finset.card_range]
    have cB : B.card = j + 1 := by
      rw [hB, Finset.card_image_of_injective _ (fun x y h => inj (Nat.eq_of_mul_eq_mul_left (by omega) h)), Finset.card_range]
    have cI : (A ∩ B).card ≤ k := by
      have : A ∩ B ⊆ (Finset.Icc 1 k).image fun x => k * x := by
        intro x hx
        simp only [hA, hB, Finset.mem_inter, Finset.mem_image, Finset.mem_range] at hx
        obtain ⟨⟨i, -, hi⟩, l, -, hl⟩ := hx
        exact Finset.mem_image.mpr ⟨U a (l + 2), Finset.mem_Icc.mpr ⟨U_pos ha (l + 1),
          atfedes ha hk (by omega) (hl.trans hi.symm)⟩, hl⟩
      refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
      simp
    have sub : A ∪ B ⊆ (Finset.Icc 1 v).filter (HetesMaximum.Piller a k) := by
      intro x hx
      simp only [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact ⟨⟨U_pos ha (i + 1), (U_mono ha (by omega)).trans h1⟩, i + 2, by omega, Or.inl (e _)⟩
      · have := U_pos ha (i + 1)
        exact ⟨⟨Nat.mul_pos (by omega) this, (Nat.mul_le_mul_left k (U_mono ha (by omega))).trans h3⟩, i + 2, by omega,
          Or.inr (by rw [e])⟩
    have c := Finset.card_le_card sub
    have u := Finset.card_union_add_card_inter A B
    unfold Dk; omega

/-- **Az ütem nem függ a szorzótól:** minden k ≥ 2 szorzóra a pillérek száma v-ig osztva ln v-vel 2/ln λ-hoz tart.
A főegység harmadik útjához tehát nem kell a kettőzést választani; csak az számít, hogy két sor van. -/
theorem utem_barmely_szorzo {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    Tendsto (fun v : ℕ => (Dk a k v : ℝ) / log v) atTop (𝓝 (2 / log (bet a))) := by
  have hb := bet_gt_one ha
  refine lim_of_bdd (C := logb (bet a) k + k + 4) hb ?_
  filter_upwards [eventually_ge_atTop (k * a)] with v hv
  have hka : a ≤ k * a := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨m, m1, m2⟩ := meddig (k := 1) ha le_rfl (by omega : 1 * a ≤ v)
  obtain ⟨j, j1, j2⟩ := meddig ha (by omega : 1 ≤ k) hv
  rw [one_mul] at m1 m2
  obtain ⟨d1, d2⟩ := Dk_korlat ha hk m1 m2 j1 j2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hvR : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have K : 0 ≤ logb (bet a) k := logb_nonneg hb (by exact_mod_cast (by omega : 1 ≤ k))
  have q : logb (bet a) (v / k) = logb (bet a) v - logb (bet a) k := logb_div hvR.ne' hk0.ne'
  have a1 : (m : ℝ) ≤ logb (bet a) v := by
    rw [le_logb_iff_rpow_le hb hvR, rpow_natCast]; exact (pow_le_U ha m).1.trans (by exact_mod_cast m1)
  have a2 : logb (bet a) v < m + 2 := by
    rw [logb_lt_iff_lt_rpow hb hvR, show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    exact lt_of_lt_of_le (by exact_mod_cast m2) (U_le_pow ha (m + 2)).1
  have b1 : (j : ℝ) ≤ logb (bet a) (v / k) := by
    rw [le_logb_iff_rpow_le hb (by positivity), rpow_natCast, le_div_iff₀ hk0]
    have : (k * U a (j + 2) : ℝ) ≤ v := by exact_mod_cast j1
    nlinarith [(pow_le_U ha j).1]
  have b2 : logb (bet a) (v / k) < j + 2 := by
    rw [logb_lt_iff_lt_rpow hb (by positivity), show ((j : ℝ) + 2) = ((j + 2 : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      div_lt_iff₀ hk0]
    have : (v : ℝ) < k * U a (j + 3) := by exact_mod_cast j2
    nlinarith [(U_le_pow ha (j + 2)).1]
  have d1' : (Dk a k v : ℝ) ≤ m + j + 4 := by exact_mod_cast d1
  have d2' : (m : ℝ) + j + 1 ≤ Dk a k v + k := by exact_mod_cast d2
  rw [abs_le]; constructor <;> linarith

/-- Ezért a szabály bármely két (akár különböző) szorzóval számolt ütemből visszaolvasható. -/
theorem visszaolvas {a b k l : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) (hl : 2 ≤ l) {C : ℝ}
    (h1 : Tendsto (fun v : ℕ => (Dk a k v : ℝ) / log v) atTop (𝓝 C))
    (h2 : Tendsto (fun v : ℕ => (Dk b l v : ℝ) / log v) atTop (𝓝 C)) : a = b := by
  have e1 := tendsto_nhds_unique h1 (utem_barmely_szorzo ha hk)
  have e2 := tendsto_nhds_unique h2 (utem_barmely_szorzo hb hl)
  exact rate_injective ha hb (e1 ▸ lag_family ha) (e2 ▸ lag_family hb)

end Valasztasok

#print axioms Valasztasok.egyenlo_suly
#print axioms Valasztasok.tortenetek_sulya
#print axioms Valasztasok.allapot
#print axioms Valasztasok.alak_egy_lepes
#print axioms Valasztasok.nincs_valtozatlan
#print axioms Valasztasok.alak_ket_lepes
#print axioms Valasztasok.fenyiranyok
#print axioms Valasztasok.koordinatak
#print axioms Valasztasok.mindent_general
#print axioms Valasztasok.kezdopar
#print axioms Valasztasok.szorzo
#print axioms Valasztasok.pell_ellenpelda
#print axioms Valasztasok.utem_barmely_szorzo
#print axioms Valasztasok.visszaolvas
