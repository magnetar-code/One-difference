/-
  PillerSzam.lean
  Dotti három kézi tétele gépi bizonyítással (2026-12-29).

  1. MEGMARADÓ NAGYSÁG. Elég annyit feltenni, hogy egy négyzetes mennyiség NAGYSÁGA minden lépésben megmarad. Ebből
     már következik, hogy a lépés az előjelét megfordítja, hogy skálától eltekintve egyetlen ilyen mennyiség van, és
     hogy ennek pontosan két nulliránya van, a két fényirány (`nagysag`, `fenyiranyok`).
  2. A SZABÁLY ALAKJA. x(n+2) = A·x(n+1) + B·x(n), A és B tetszőleges valós szám, a sor MINDKÉT irányban fut, 0-ból és a
     legkisebb különbségből indul. Ekkor A egész, B = 1 vagy −1 (`egyutthatok`). Ha az első különbség a legkisebb, és a
     sor nem marad korlátos, akkor a sor a Fibonacci-sor (`fibonacci`). Csak jövőbe futó sorra ez nem igaz (`csak_jovo`).
  3. A PILLÉRSOROK SZÁMA. K különböző szorzók véges halmaza, r = |K| sor. Két sor közös tagja legfeljebb k²
     (`kozos_tag`), ezért a pillérek üteme C = r/ln λ (`utem`). Az ütemből és a mozgásból vagy az ingadozásból r
     visszaolvasható (`sorok_szama`), és a 4V·sinh²(1/C) = 1 híd pontosan akkor áll, ha r = 2 (`hid_pontosan_ketto`).
     Az ütem magában nem elég: a = 1 egy sorral és a = 4 három sorral ugyanazt adja (`elfajulas`).

  A tételek és a kézi bizonyítások: Dotti (ChatGPT). A gépi bizonyítás: Opus (Claude, Anthropic). Az egy különbség, a
  legkisebb különbség mint mértékegység, a pillérek: Molnár Gábor.
-/
import Spek.Valasztasok
import Spek.Mertekegyseg

namespace PillerSzam

open Real Filter Topology

/-! ### 1. A megmaradó nagyság -/

open Valasztasok (Q) in
/-- Ha két négyzetes alak szorzata mindenütt nulla, az egyik mindenütt nulla. -/
lemma szorzat_nulla {α β γ α' β' γ' : ℝ} (h : ∀ x y, Q α β γ x y * Q α' β' γ' x y = 0) :
    (α = 0 ∧ β = 0 ∧ γ = 0) ∨ (α' = 0 ∧ β' = 0 ∧ γ' = 0) := by
  open Polynomial in
  have e : (C α * X ^ 2 + C β * X + C γ : ℝ[X]) * (C α' * X ^ 2 + C β' * X + C γ') = 0 := by
    refine Polynomial.funext fun x => ?_
    have := h x 1
    simp only [Q] at this
    simp only [eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_zero]
    linear_combination this
  have k : ∀ {p q r : ℝ}, (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r) = 0 →
      p = 0 ∧ q = 0 ∧ r = 0 := by
    intro p q r h
    have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 := congrArg (Polynomial.eval (-1)) h
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, h0⟩
  exact (mul_eq_zero.mp e).imp k k

open Valasztasok in
/-- **A nagyság megmarad:** ha egy nem nulla négyzetes alak nagyságát a lépés megőrzi, akkor az alak a Cassini-alak
többszöröse, és a lépés az előjelét mindig megfordítja. -/
theorem nagysag {a : ℝ} (ha : a ≠ 0) {α β γ : ℝ} (hn : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) :
    (∀ x y, |Q α β γ (a * x + y) x| = |Q α β γ x y|) ↔
      α ≠ 0 ∧ β = -a * α ∧ γ = -α ∧ ∀ x y, Q α β γ (a * x + y) x = -Q α β γ x y := by
  constructor
  · intro h
    have p : ∀ x y, Q (α * a ^ 2 + β * a + γ - α) (2 * a * α + β - β) (α - γ) x y *
        Q (α * a ^ 2 + β * a + γ + α) (2 * a * α + β + β) (α + γ) x y = 0 := by
      intro x y
      have := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (h x y)
      simp only [Q] at this ⊢
      linear_combination this
    rcases szorzat_nulla p with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact absurd (nincs_valtozatlan ha (α := α) (β := β) (γ := γ) fun x y => by
        simp only [Q]; linear_combination x ^ 2 * h1 + x * y * h2 + y ^ 2 * h3) hn
    · have s : ∀ x y, Q α β γ (a * x + y) x = -Q α β γ x y := fun x y => by
        simp only [Q]; linear_combination x ^ 2 * h1 + x * y * h2 + y ^ 2 * h3
      obtain ⟨b, g⟩ := (alak_egy_lepes a α β γ).mp s
      refine ⟨fun z => hn ⟨z, by rw [b, z, mul_zero], by rw [g, z, neg_zero]⟩, b, g, s⟩
  · rintro ⟨-, -, -, s⟩ x y; rw [s, abs_neg]

open Valasztasok in
/-- **A két fényirány:** a megmaradó mennyiség két egyenes mentén nulla, u = λx + y és v = y − x/λ mentén; a lépés az
u-t λ-val, a v-t −1/λ-val szorozza. Nem kell külön feltenni. -/
theorem fenyiranyok {a l α : ℝ} (hα : α ≠ 0) (hl0 : l ≠ 0) (hl : l ^ 2 = a * l + 1) (x y : ℝ) :
    Q α (-a * α) (-α) x y = -α * ((l * x + y) * (y - l⁻¹ * x)) ∧
      (Q α (-a * α) (-α) x y = 0 ↔ l * x + y = 0 ∨ y - l⁻¹ * x = 0) ∧
      l * (a * x + y) + x = l * (l * x + y) ∧ x - l⁻¹ * (a * x + y) = -l⁻¹ * (y - l⁻¹ * x) := by
  have hi : l⁻¹ = l - a := by field_simp; linear_combination -hl
  have e : Q α (-a * α) (-α) x y = -α * ((l * x + y) * (y - l⁻¹ * x)) := by
    simp only [Q]; rw [hi]; linear_combination (-α * x ^ 2) * hl
  refine ⟨e, ?_, by linear_combination (-x) * hl, by rw [hi]; linear_combination (-x) * hl⟩
  rw [e, mul_eq_zero, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hα)]

/-! ### 2. A szabály alakja a legkisebb különbségből -/

open Mertekegyseg

/-- Kétirányú, kéttagú szabály, tetszőleges valós együtthatókkal. -/
def Ketiranyu (A B : ℝ) (x : ℤ → ℝ) : Prop := ∀ n, x (n + 2) = A * x (n + 1) + B * x n

/-- **Az együtthatók:** A egész, és B = 1 vagy B = −1. -/
theorem egyutthatok {G : AddSubgroup ℝ} {d A B : ℝ} (h : Legkisebb G d) {x : ℤ → ℝ} (hx : Ketiranyu A B x)
    (h0 : x 0 = 0) (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) : (∃ k : ℤ, A = k) ∧ (B = 1 ∨ B = -1) := by
  have hd := h.1.2.ne'
  obtain ⟨p, hp⟩ := (minden_egesz h).mp (hG 2)
  obtain ⟨q, hq⟩ := (minden_egesz h).mp (hG 3)
  obtain ⟨r, hr⟩ := (minden_egesz h).mp (hG (-1))
  have e2 := hx 0; have e3 := hx 1; have e1 := hx (-1)
  norm_num at e1 e2 e3
  rw [h0, h1, hp] at e2; rw [hq, hp, h1] at e3; rw [h1, h0, hr] at e1
  have hA : A = p := mul_right_cancel₀ hd (by linear_combination -e2)
  have hB : B = ((q - p ^ 2 : ℤ) : ℝ) := by
    push_cast; exact mul_right_cancel₀ hd (by rw [hA] at e3; linear_combination -e3)
  refine ⟨⟨p, hA⟩, ?_⟩
  have u : (q - p ^ 2) * r = 1 := by
    have : B * r = 1 := mul_right_cancel₀ hd (by linear_combination -e1)
    rw [hB] at this; exact_mod_cast this
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ u) with k | k
  · left; rw [hB, k]; norm_num
  · right; rw [hB, k]; norm_num

/-- A = 1, B = −1 mellett a sor hat lépésenként ismétlődik: 0, 1, 1, 0, −1, −1. Nem nő. -/
theorem hatos {x : ℤ → ℝ} (hx : Ketiranyu 1 (-1) x) (n : ℤ) : x (n + 3) = -x n ∧ x (n + 6) = x n := by
  have k : ∀ n, x (n + 3) = -x n := fun n => by
    have a1 := hx n; have a2 := hx (n + 1)
    rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at a2
    linarith
  exact ⟨k n, by rw [show n + 6 = n + 3 + 3 by ring, k, k, neg_neg]⟩

lemma hatos_korlat {x : ℤ → ℝ} (hx : Ketiranyu 1 (-1) x) : ∃ M, ∀ n, |x n| ≤ M := by
  refine ⟨|x 0| + |x 1| + |x 2|, fun n => ?_⟩
  have k := fun n => (hatos hx n).1
  have per : ∀ m : ℤ, ∀ i : ℤ, |x (i + 3 * m)| = |x i| := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => intro i; rw [show i + 3 * ((m : ℤ) + 1) = i + 3 * m + 3 by ring, k, abs_neg, ih]
    | pred m ih =>
      intro i
      rw [← ih i, show i + 3 * (-(m : ℤ)) = i + 3 * (-(m : ℤ) - 1) + 3 by ring, k, abs_neg]
  have hn := Int.emod_add_mul_ediv n 3
  rw [← hn, per]
  have b0 := Int.emod_nonneg n (show (3 : ℤ) ≠ 0 by norm_num)
  have b1 := Int.emod_lt_of_pos n (show (0 : ℤ) < 3 by norm_num)
  have p0 := abs_nonneg (x 0); have p1 := abs_nonneg (x 1); have p2 := abs_nonneg (x 2)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with e | e | e <;> rw [e] <;> linarith

/-- **A Fibonacci-sor a legkisebb különbségből:** a szabály együtthatóiról csak annyit teszünk fel, hogy valósak. Ha a sor
mindkét irányban fut, az első különbség a legkisebb, és a sor nem marad korlátos, akkor A = B = 1, és a sor d-vel mérve a
Fibonacci-sor, visszafelé váltakozó előjellel. -/
theorem fibonacci {G : AddSubgroup ℝ} {d A B : ℝ} (h : Legkisebb G d) {x : ℤ → ℝ} (hx : Ketiranyu A B x)
    (h0 : x 0 = 0) (h1 : x 1 = d) (hG : ∀ n, x n ∈ G) (hk : x 2 - x 0 = d) (hn : ¬∃ M, ∀ n, |x n| ≤ M) :
    A = 1 ∧ B = 1 ∧ ∀ n : ℕ, x n / d = Nat.fib n ∧ x (-n) / d = (-1) ^ (n + 1) * Nat.fib n := by
  have hd := h.1.2.ne'
  have hA : A = 1 := by
    have e2 := hx 0; norm_num at e2
    exact mul_right_cancel₀ hd (by rw [h0, h1] at e2; linarith)
  subst hA
  have hB : B = 1 := by
    rcases (egyutthatok h hx h0 h1 hG).2 with b | b
    · exact b
    · subst b; exact absurd (hatos_korlat hx) hn
  subst hB
  have f : ∀ n : ℕ, x n = Nat.fib n * d ∧ x (n + 1) = Nat.fib (n + 1) * d := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := hx n
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring, this, ih.1, ih.2, Nat.fib_add_two]; push_cast; ring
  have g : ∀ n : ℕ, x (-n) = (-1) ^ (n + 1) * Nat.fib n * d ∧ x (-n - 1) = (-1) ^ (n + 2) * Nat.fib (n + 1) * d := by
    intro n
    induction n with
    | zero =>
      have := hx (-1); norm_num at this
      refine ⟨by simp [h0], ?_⟩
      norm_num; linarith
    | succ n ih =>
      refine ⟨by push_cast; rw [neg_add]; exact ih.2, ?_⟩
      have := hx (-(n : ℤ) - 2)
      rw [show -(n : ℤ) - 2 + 2 = -n by ring, show -(n : ℤ) - 2 + 1 = -n - 1 by ring, ih.1, ih.2] at this
      push_cast
      rw [show -((n : ℤ) + 1) - 1 = -n - 2 by ring, Nat.fib_add_two]; push_cast
      linear_combination -this
  exact ⟨rfl, rfl, fun n => ⟨by rw [(f n).1]; field_simp, by rw [(g n).1]; field_simp⟩⟩

/-- **A visszafelé futás kell:** csak előre futó egész sorra B lehet 2 is (0, 1, 1, 3, 5, 11, …). -/
theorem csak_jovo : ∃ x : ℕ → ℤ, x 0 = 0 ∧ x 1 = 1 ∧ x 2 - x 0 = 1 ∧ ∀ n, x (n + 2) = 1 * x (n + 1) + 2 * x n := by
  let y : ℕ → ℤ × ℤ := fun n => Nat.rec (0, 1) (fun _ p => (p.2, p.2 + 2 * p.1)) n
  exact ⟨fun n => (y n).1, rfl, rfl, rfl, fun n => by show (y n).2 + 2 * (y n).1 = 1 * (y n).2 + 2 * (y n).1; ring⟩

/-! ### 3. A pillérsorok száma -/

open IdoCsalad Valasztasok

/-- **Két sor közös tagja legfeljebb k²:** ha l < k és k·U(n) = l·U(m), akkor ez a szám legfeljebb k². -/
theorem kozos_tag {a k l m n : ℕ} (ha : 1 ≤ a) (hl : 1 ≤ l) (hlk : l < k) (hn : 1 ≤ n) (h : k * U a n = l * U a m) :
    k * U a n ≤ k ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have pn := U_pos ha n
  have hlt : n + 1 < m := by
    by_contra! c
    have := Nat.mul_le_mul_left l (U_mono ha c)
    nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have e : U a (n + 1 + d + 1) = U a (d + 2) * U a (n + 1) + U a (d + 1) * U a n := by
    rw [show n + 1 + d + 1 = (d + 1) + n + 1 by ring, U_ketszer]
  rw [e] at h
  have dv : U a (n + 1) ∣ (l * U a (d + 1)) * U a n := by
    have : U a (n + 1) ∣ (l * U a (d + 2)) * U a (n + 1) + (l * U a (d + 1)) * U a n :=
      ⟨k, by linear_combination -h⟩
    exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).mp this
  have dv2 := (U_rel a n).symm.dvd_of_dvd_mul_right dv
  have l1 := Nat.le_of_dvd (Nat.mul_pos hl (U_pos ha d)) dv2
  have l2 : l * U a (d + 2) ≤ k := by
    refine Nat.le_of_mul_le_mul_right (c := U a (n + 1)) ?_ pn
    rw [h]; nlinarith [Nat.zero_le (l * (U a (d + 1) * U a n))]
  have l3 := Nat.mul_le_mul_left l (U_mono ha (show d + 1 ≤ d + 2 by omega))
  rw [sq]; exact Nat.mul_le_mul_left k (by omega)

open Classical in
/-- Egy sor tagjai v-ig. -/
noncomputable def sor (a k v : ℕ) : Finset ℕ := (Finset.Icc 1 v).filter fun x => ∃ i, 1 ≤ i ∧ k * U a i = x

open Classical in
/-- A pillérek v-ig, a K szorzóival; ami több sorban is szerepel, egyszer számít. -/
noncomputable def pillerek (a : ℕ) (K : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (Finset.Icc 1 v).filter fun x => ∃ k ∈ K, ∃ i, 1 ≤ i ∧ k * U a i = x

lemma pillerek_eq (a : ℕ) (K : Finset ℕ) (v : ℕ) : pillerek a K v = K.biUnion fun k => sor a k v := by
  ext x; simp only [pillerek, sor, Finset.mem_filter, Finset.mem_biUnion]; tauto

/-- A pillérek száma a sorok hosszának összege, legfeljebb |K|·M² eltéréssel. -/
lemma osszeg_korlat {a M : ℕ} (ha : 1 ≤ a) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ M) (v : ℕ) :
    (pillerek a K v).card ≤ ∑ k ∈ K, (sor a k v).card ∧
      ∑ k ∈ K, (sor a k v).card ≤ (pillerek a K v).card + K.card * M ^ 2 := by
  classical
  rw [pillerek_eq]
  refine ⟨Finset.card_biUnion_le, ?_⟩
  set T := Finset.Icc 1 (M ^ 2)
  have dis : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (sor a k v \ T) (sor a l v \ T) := by
    have key : ∀ k ∈ K, ∀ l ∈ K, l < k → Disjoint (sor a k v \ T) (sor a l v \ T) := by
      intro k hk l hl hlk
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [sor, T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      obtain ⟨⟨⟨x1, -⟩, i, hi, e1⟩, nT⟩ := h1
      obtain ⟨⟨-, j, -, e2⟩, -⟩ := h2
      have := kozos_tag ha (hK l hl).1 hlk hi (e1.trans e2.symm)
      have := Nat.pow_le_pow_left (hK k hk).2 2
      exact nT ⟨x1, by omega⟩
    intro k hk l hl hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (key l hl k hk h).symm
    · exact key k hk l hl h
  have c1 : (K.biUnion fun k => sor a k v \ T).card = ∑ k ∈ K, (sor a k v \ T).card := Finset.card_biUnion dis
  have c2 : (K.biUnion fun k => sor a k v \ T).card ≤ (K.biUnion fun k => sor a k v).card :=
    Finset.card_le_card (Finset.biUnion_mono fun k _ => Finset.sdiff_subset)
  have c3 : ∑ k ∈ K, (sor a k v).card ≤ ∑ k ∈ K, ((sor a k v \ T).card + M ^ 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have := Finset.card_le_card_sdiff_add_card (s := sor a k v) (t := T)
    simpa [T] using this
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at c3
  omega

/-- Egyetlen sor hossza v-ig: ln v/ln λ, korlátos hibával. -/
lemma sor_korlat {a k v : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hv : k * a ≤ v) :
    |((sor a k v).card : ℝ) - logb (bet a) v| ≤ logb (bet a) k + 2 := by
  classical
  have hb := bet_gt_one ha
  obtain ⟨j, j1, j2⟩ := meddig ha hk hv
  have hka : 0 < k * a := Nat.mul_pos hk ha
  have up : (sor a k v).card ≤ j + 2 := by
    have : sor a k v ⊆ (Finset.Icc 1 (j + 2)).image fun i => k * U a i := by
      intro x hx
      simp only [sor, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨-, hx⟩, i, hi, rfl⟩ := hx
      refine Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, ?_⟩, rfl⟩
      by_contra! c
      have := Nat.mul_le_mul_left k (U_mono ha (show j + 3 ≤ i by omega)); omega
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp
  have lo : j + 1 ≤ (sor a k v).card := by
    have inj : Function.Injective fun i => k * U a (i + 2) := fun x y h =>
      (strictMono_nat_of_lt_succ fun i => U_no ha i).injective (Nat.eq_of_mul_eq_mul_left (by omega) h)
    have : (Finset.range (j + 1)).image (fun i => k * U a (i + 2)) ⊆ sor a k v := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hi
      simp only [sor, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hk (U_pos ha (i + 1)), (Nat.mul_le_mul_left k (U_mono ha (by omega))).trans j1⟩,
        i + 2, by omega, rfl⟩
    have := Finset.card_le_card this
    rwa [Finset.card_image_of_injective _ inj, Finset.card_range] at this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hvR : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have K : 0 ≤ logb (bet a) k := logb_nonneg hb (by exact_mod_cast hk)
  have q : logb (bet a) (v / k) = logb (bet a) v - logb (bet a) k := logb_div hvR.ne' hk0.ne'
  have b1 : (j : ℝ) ≤ logb (bet a) (v / k) := by
    rw [le_logb_iff_rpow_le hb (by positivity), rpow_natCast, le_div_iff₀ hk0]
    have : (k * U a (j + 2) : ℝ) ≤ v := by exact_mod_cast j1
    nlinarith [(pow_le_U ha j).1]
  have b2 : logb (bet a) (v / k) < j + 2 := by
    rw [logb_lt_iff_lt_rpow hb (by positivity), show ((j : ℝ) + 2) = ((j + 2 : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      div_lt_iff₀ hk0]
    have : (v : ℝ) < k * U a (j + 3) := by exact_mod_cast j2
    nlinarith [(U_le_pow ha (j + 2)).1]
  have up' : ((sor a k v).card : ℝ) ≤ j + 2 := by exact_mod_cast up
  have lo' : (j : ℝ) + 1 ≤ (sor a k v).card := by exact_mod_cast lo
  rw [abs_le]; constructor <;> linarith

/-- **Az ütem r sorral:** a pillérek száma v-ig osztva ln v-vel r/ln λ-hoz tart, ahol r a sorok száma. A szorzók értéke
nem számít. -/
theorem utem {a : ℕ} (ha : 1 ≤ a) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) :
    Tendsto (fun v : ℕ => ((pillerek a K v).card : ℝ) / log v) atTop (𝓝 (K.card / log (bet a))) := by
  have hb := bet_gt_one ha
  have hl := log_pos hb
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ∈ K, k ≤ M := ⟨K.sup id, fun k hk => Finset.le_sup (f := id) hk⟩
  set C : ℝ := ∑ k ∈ K, (logb (bet a) k + 2) + K.card * M ^ 2
  have h0 : Tendsto (fun v : ℕ => C / log v) atTop (𝓝 0) := Idotengely.log_atTop.const_div_atTop C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop (M * a), eventually_ge_atTop 2] with v hv h2
  have hlv : 0 < log (v : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < v))
  obtain ⟨o1, o2⟩ := osszeg_korlat ha (fun k hk => ⟨hK k hk, hM k hk⟩) v
  have s : |∑ k ∈ K, ((sor a k v).card : ℝ) - K.card * logb (bet a) v| ≤ ∑ k ∈ K, (logb (bet a) k + 2) := by
    have : ∑ k ∈ K, ((sor a k v).card : ℝ) - K.card * logb (bet a) v = ∑ k ∈ K, (((sor a k v).card : ℝ) - logb (bet a) v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk =>
      sor_korlat ha (hK k hk) ((Nat.mul_le_mul_right a (hM k hk)).trans hv))
  have o1' : ((pillerek a K v).card : ℝ) ≤ ∑ k ∈ K, ((sor a k v).card : ℝ) := by exact_mod_cast o1
  have o2' : ∑ k ∈ K, ((sor a k v).card : ℝ) ≤ (pillerek a K v).card + K.card * M ^ 2 := by exact_mod_cast o2
  have d : |((pillerek a K v).card : ℝ) - K.card * logb (bet a) v| ≤ C := by
    have t : (0 : ℝ) ≤ K.card * M ^ 2 := by positivity
    rw [abs_le] at s ⊢; constructor <;> simp only [C] <;> linarith [s.1, s.2]
  have e : ((pillerek a K v).card : ℝ) / log v - K.card / log (bet a) =
      ((pillerek a K v).card - K.card * logb (bet a) v) / log v := by
    unfold logb; field_simp
  rw [e, norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos hlv]
  exact div_le_div_of_nonneg_right d hlv.le

/-- A pillérek üteme az a szabálynál, a K szorzóival. -/
def Utem (a : ℕ) (K : Finset ℕ) (C : ℝ) : Prop :=
  Tendsto (fun v : ℕ => ((pillerek a K v).card : ℝ) / log v) atTop (𝓝 C)

open Spektrum Visszafejtes

lemma arsinh_V {a : ℕ} (ha : 0 < a) : 2 * arsinh (1 / (2 * √(VV a))) = log (lam a) := by
  have h1 := one_lt_lam ha
  have p := lam_pos ha
  have v := VV_pos ha
  have g := mozgas_ingadozas ha
  have hs : 0 ≤ sinh (log (lam a) / 2) := sinh_nonneg_iff.mpr (by linarith [log_pos h1])
  have c : gam a - 1 = 2 * sinh (log (lam a) / 2) ^ 2 := by
    rw [gam, show log (lam a) = 2 * (log (lam a) / 2) by ring, cosh_two_mul, cosh_sq,
      show 2 * (log (lam a) / 2) / 2 = log (lam a) / 2 by ring]; ring
  rw [c] at g
  have e : 1 / (2 * √(VV a)) = sinh (log (lam a) / 2) := by
    have q : √(VV a) ^ 2 = VV a := sq_sqrt v.le
    have hq : 0 < √(VV a) := sqrt_pos.mpr v
    rw [div_eq_iff (by positivity)]
    have : (sinh (log (lam a) / 2) * (2 * √(VV a))) ^ 2 = 1 := by rw [mul_pow, mul_pow, q]; linear_combination g
    have nn := mul_nonneg hs (by positivity : (0 : ℝ) ≤ 2 * √(VV a))
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (this.trans (one_pow 2).symm)) with k | k
    · exact k.symm
    · linarith
  rw [e, arsinh_sinh]; ring

/-- **A sorok száma visszaolvasható:** az ütemből és a mozgásból (r = C·arcosh γ), vagy az ütemből és az ingadozásból
(r = 2C·arsinh(1/(2√V))). -/
theorem sorok_szama {a : ℕ} (ha : 0 < a) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {C V : ℝ} (hC : Utem a K C)
    (hV : Tendsto (szoras a) atTop (𝓝 V)) :
    (K.card : ℝ) = C * arcosh (gam a) ∧ (K.card : ℝ) = 2 * C * arsinh (1 / (2 * √V)) := by
  have hl := log_pos (one_lt_lam ha)
  have e := tendsto_nhds_unique hC (utem ha hK)
  rw [← lam_bet] at e
  have eV := tendsto_nhds_unique hV (szoras_lim ha)
  have r : (K.card : ℝ) = C * log (lam a) := by rw [e]; field_simp
  refine ⟨by rw [gam, arcosh_cosh hl.le, r], ?_⟩
  rw [eV, show 2 * C * arsinh (1 / (2 * √(VV a))) = C * (2 * arsinh (1 / (2 * √(VV a)))) by ring, arsinh_V ha, r]

/-- **Az általános híd:** r sorral 4V·sinh²(r/(2C)) = 1 és 4·sinh²(r/C) = a². -/
theorem altalanos_hid {a : ℕ} (ha : 0 < a) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) (h0 : K.Nonempty) {C V : ℝ}
    (hC : Utem a K C) (hV : Tendsto (szoras a) atTop (𝓝 V)) :
    4 * V * sinh (K.card / (2 * C)) ^ 2 = 1 ∧ 4 * sinh (K.card / C) ^ 2 = (a : ℝ) ^ 2 := by
  have hl := log_pos (one_lt_lam ha)
  have e := tendsto_nhds_unique hC (utem ha hK)
  rw [← lam_bet] at e
  have hr : (K.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h0).ne'
  have e1 : (K.card : ℝ) / C = log (lam a) := by rw [e]; field_simp
  have e2 : (K.card : ℝ) / (2 * C) = log (lam a) / 2 := by rw [← e1]; field_simp
  have g := mozgas_ingadozas ha
  have c : gam a - 1 = 2 * sinh (log (lam a) / 2) ^ 2 := by
    rw [gam, show log (lam a) = 2 * (log (lam a) / 2) by ring, cosh_two_mul, cosh_sq,
      show 2 * (log (lam a) / 2) / 2 = log (lam a) / 2 by ring]; ring
  constructor
  · rw [e2, tendsto_nhds_unique hV (szoras_lim ha)]; rw [c] at g; linear_combination g
  · rw [e1, a_sinh ha]; ring

/-- **Pontosan kettő:** az idő-tengely és az ingadozás hídja, 4V·sinh²(1/C) = 1, pontosan akkor áll, ha két pillérsor van. -/
theorem hid_pontosan_ketto {a : ℕ} (ha : 0 < a) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) (h0 : K.Nonempty) {C V : ℝ}
    (hC : Utem a K C) (hV : Tendsto (szoras a) atTop (𝓝 V)) :
    4 * V * sinh (1 / C) ^ 2 = 1 ↔ K.card = 2 := by
  have h := (altalanos_hid ha hK h0 hC hV).1
  have hl := log_pos (one_lt_lam ha)
  have e := tendsto_nhds_unique hC (utem ha hK)
  rw [← lam_bet] at e
  have hr : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr h0
  have hC0 : 0 < C := by rw [e]; positivity
  have hV0 : 0 < V := by rw [tendsto_nhds_unique hV (szoras_lim ha)]; exact VV_pos ha
  constructor
  · intro k
    have q : sinh (1 / C) ^ 2 = sinh (K.card / (2 * C)) ^ 2 := mul_left_cancel₀ (by positivity : 4 * V ≠ 0) (k.trans h.symm)
    have q := (sq_eq_sq₀ (sinh_nonneg_iff.mpr (by positivity)) (sinh_nonneg_iff.mpr (by positivity))).mp q
    have q := sinh_injective q
    have : (K.card : ℝ) = 2 := by field_simp at q; linarith
    exact_mod_cast this
  · intro k
    have q : ((2 : ℕ) : ℝ) / (2 * C) = 1 / C := by push_cast; field_simp
    rw [k, q] at h; exact h

/-- **Az ütem magában nem elég:** a = 1 egy sorral és a = 4 három sorral pontosan ugyanazt az ütemet adja, mert λ(4) = φ³. -/
theorem elfajulas : ∃ C, Utem 1 {1} C ∧ Utem 4 {1, 2, 3} C := by
  have h1 := utem (a := 1) le_rfl (K := {1}) (by simp)
  have h4 := utem (a := 4) (by norm_num) (K := {1, 2, 3}) (by simp)
  refine ⟨_, h1, ?_⟩
  have hl := log_pos (one_lt_lam one_pos)
  have b : bet 4 = bet 1 ^ 3 := by
    have s1 := bet_sq 1
    have p1 := bet_pos 1; have p4 := bet_pos 4
    have s4 := bet_sq 4
    push_cast at s1 s4
    have : (bet 4 - bet 1 ^ 3) * (bet 4 + bet 1 ^ 3 - 4) = 0 := by
      have c3 : bet 1 ^ 3 = 2 * bet 1 + 1 := by linear_combination (bet 1 + 1) * s1
      rw [c3]; linear_combination s4 - 4 * s1
    rcases mul_eq_zero.mp this with k | k
    · linarith
    · exfalso
      have g := bet_gt_one (a := 1) le_rfl
      have g4 : 4 < bet 4 := by nlinarith
      have : 0 < bet 1 ^ 3 := by positivity
      linarith
  have e : ((({1, 2, 3} : Finset ℕ).card : ℕ) : ℝ) / log (bet 4) = ((({1} : Finset ℕ).card : ℕ) : ℝ) / log (bet 1) := by
    rw [lam_bet] at hl
    rw [b, log_pow]; simp only [Finset.card_singleton]
    rw [show ({1, 2, 3} : Finset ℕ).card = 3 by rfl]; push_cast; field_simp
  rw [← e]; exact h4

end PillerSzam

#print axioms PillerSzam.nagysag
#print axioms PillerSzam.fenyiranyok
#print axioms PillerSzam.egyutthatok
#print axioms PillerSzam.hatos
#print axioms PillerSzam.fibonacci
#print axioms PillerSzam.csak_jovo
#print axioms PillerSzam.kozos_tag
#print axioms PillerSzam.utem
#print axioms PillerSzam.sorok_szama
#print axioms PillerSzam.altalanos_hid
#print axioms PillerSzam.hid_pontosan_ketto
#print axioms PillerSzam.elfajulas
