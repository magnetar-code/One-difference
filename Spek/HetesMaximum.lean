/-
A hetes a legnagyobb lehetséges első kimaradó szám.
A hetes, a kettőzés és a kimaradó számok: Molnár Gábor. A mai kérdés, a tétel és a formalizálás:
Opus (Anthropic), 2026. december 27.

G x y a : x, y, a·y + x, …  (G(n+2) = a·G(n+1) + G(n)), pozitív egész kezdőpárral.
Pillér: G(n) vagy k·G(n). A 0, 1 kezdésű U sor pozitív tagjai: G 1 a a.
-/
import Mathlib

namespace HetesMaximum

/-- A szabály sora tetszőleges kezdőpárral. -/
def G (x y a : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | n + 2 => a * G x y a (n + 1) + G x y a n

/-- v pillér. -/
def P (x y a k v : ℕ) : Prop := ∃ n, G x y a n = v ∨ k * G x y a n = v

/-- m az első kimaradó pozitív egész. -/
def Elso (Q : ℕ → Prop) (m : ℕ) : Prop := 1 ≤ m ∧ (∀ v, 1 ≤ v → v < m → Q v) ∧ ¬ Q m

lemma elso_egy {Q : ℕ → Prop} {m l : ℕ} (h : Elso Q m) (h' : Elso Q l) : m = l := by
  rcases lt_trichotomy m l with c | c | c
  · exact absurd (h'.2.1 m h.1 c) h.2.2
  · exact c
  · exact absurd (h.2.1 l h'.1 c) h'.2.2

variable {x y a k : ℕ}

lemma G_pos (hx : 1 ≤ x) (hy : 1 ≤ y) : ∀ n, 1 ≤ G x y a n
  | 0 => hx
  | 1 => hy
  | n + 2 => by have := G_pos hx hy n; show 1 ≤ a * G x y a (n + 1) + G x y a n; omega

lemma G_lt (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (n : ℕ) : G x y a (n + 1) < G x y a (n + 2) := by
  have h := G_pos (a := a) hx hy n
  have h2 : G x y a (n + 1) ≤ a * G x y a (n + 1) := Nat.le_mul_of_pos_left _ ha
  show _ < a * G x y a (n + 1) + G x y a n
  omega

lemma G_index (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) : ∀ n, n + 1 ≤ G x y a (n + 1)
  | 0 => hy
  | n + 1 => by
    have h1 := G_index hx hy ha n
    have h2 := G_lt hx hy ha n
    show n + 1 + 1 ≤ G x y a (n + 2)
    omega

lemma G_two (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) : ∀ n, a * y + x ≤ G x y a (n + 2)
  | 0 => le_refl _
  | n + 1 => (G_two hx hy ha n).trans (G_lt hx hy ha (n + 1)).le

/-- A sor 7-nél nem nagyobb tagjai csak a 8-nál levágott adatoktól függnek. -/
lemma G_cap (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) {n : ℕ} (h : G x y a n ≤ 7) :
    G (min x 8) (min y 8) (min a 8) n = G x y a n := by
  match n with
  | 0 => show min x 8 = x; have : x ≤ 7 := h; omega
  | 1 => show min y 8 = y; have : y ≤ 7 := h; omega
  | n + 2 =>
    have h2 := G_two hx hy ha n
    have e1 : a ≤ a * y := Nat.le_mul_of_pos_right _ hy
    have e2 : y ≤ a * y := Nat.le_mul_of_pos_left _ ha
    rw [show min x 8 = x by omega, show min y 8 = y by omega, show min a 8 = a by omega]

/-- Visszafelé: a levágott adat kis tagjai az eredeti sornak is tagjai. -/
lemma G_uncap (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) {n : ℕ}
    (h : G (min x 8) (min y 8) (min a 8) n ≤ 7) :
    G (min x 8) (min y 8) (min a 8) n = G x y a n := by
  match n with
  | 0 => have h' : min x 8 ≤ 7 := h; show min x 8 = x; omega
  | 1 => have h' : min y 8 ≤ 7 := h; show min y 8 = y; omega
  | n + 2 =>
    have hx' : 1 ≤ min x 8 := by omega
    have hy' : 1 ≤ min y 8 := by omega
    have ha' : 1 ≤ min a 8 := by omega
    have h2 := G_two hx' hy' ha' n
    have e1 : min a 8 ≤ min a 8 * min y 8 := Nat.le_mul_of_pos_right _ hy'
    have e2 : min y 8 ≤ min a 8 * min y 8 := Nat.le_mul_of_pos_left _ ha'
    rw [show min x 8 = x by omega, show min y 8 = y by omega, show min a 8 = a by omega]

/-- Véges alak: 7-ig elég az első nyolc tag. -/
def PF (x y a k v : ℕ) : Prop := ∃ n ∈ List.range 8, G x y a n = v ∨ k * G x y a n = v

instance (x y a k v : ℕ) : Decidable (PF x y a k v) := by unfold PF; infer_instance

/-- **Levágás:** 1 ≤ v ≤ 7 pontosan akkor pillér, ha a 8-nál levágott adatokkal a véges listában van. -/
theorem P_iff (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) {v : ℕ} (hv : v ≤ 7) :
    P x y a k v ↔ PF (min x 8) (min y 8) (min a 8) (min k 8) v := by
  have idx : ∀ n, G x y a n ≤ 7 → n < 8 := by
    intro n h
    cases n with
    | zero => omega
    | succ n => have := G_index hx hy ha n; omega
  constructor
  · rintro ⟨n, h | h⟩
    · exact ⟨n, List.mem_range.2 (idx n (by omega)), Or.inl (by rw [G_cap hx hy ha (by omega), h])⟩
    · have p := G_pos (a := a) hx hy n
      have e1 : k ≤ k * G x y a n := Nat.le_mul_of_pos_right _ p
      have e2 : G x y a n ≤ k * G x y a n := Nat.le_mul_of_pos_left _ hk
      refine ⟨n, List.mem_range.2 (idx n (by omega)), Or.inr ?_⟩
      rw [G_cap hx hy ha (by omega), show min k 8 = k by omega, h]
  · rintro ⟨n, -, h | h⟩
    · exact ⟨n, Or.inl (by rw [← G_uncap hx hy ha (by omega), h])⟩
    · have p := G_pos (x := min x 8) (y := min y 8) (a := min a 8) (by omega) (by omega) n
      have e1 : min k 8 ≤ min k 8 * G (min x 8) (min y 8) (min a 8) n := Nat.le_mul_of_pos_right _ p
      have e2 : G (min x 8) (min y 8) (min a 8) n ≤ min k 8 * G (min x 8) (min y 8) (min a 8) n :=
        Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨n, Or.inr ?_⟩
      rw [← G_uncap hx hy ha (by omega), ← h, show min k 8 = k by omega]

set_option maxRecDepth 100000 in
lemma veges : ∀ x ∈ List.range 9, ∀ y ∈ List.range 9, ∀ a ∈ List.range 9, ∀ k ∈ List.range 9,
    1 ≤ x → 1 ≤ y → 1 ≤ a → 1 ≤ k →
    (PF x y a k 1 ∧ PF x y a k 2 ∧ PF x y a k 3 ∧ PF x y a k 4 ∧ PF x y a k 5 ∧ PF x y a k 6 ↔
      a = 1 ∧ k = 2 ∧ (x = 1 ∧ y = 1 ∨ x = 1 ∧ y = 2 ∨ x = 3 ∧ y = 1)) := by
  decide +kernel

/-- **Bármilyen kezdéssel:** 1-től 6-ig pontosan akkor nem marad ki semmi, ha a szabály a Fibonacci-szabály,
a szorzó a kettő, és a kezdőpár (1,1), (1,2) vagy (3,1). -/
theorem hatig_iff (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (∀ v, 1 ≤ v → v ≤ 6 → P x y a k v) ↔
      a = 1 ∧ k = 2 ∧ (x = 1 ∧ y = 1 ∨ x = 1 ∧ y = 2 ∨ x = 3 ∧ y = 1) := by
  have V := veges (min x 8) (List.mem_range.2 (by omega)) (min y 8) (List.mem_range.2 (by omega))
    (min a 8) (List.mem_range.2 (by omega)) (min k 8) (List.mem_range.2 (by omega))
    (by omega) (by omega) (by omega) (by omega)
  have e := fun v hv => P_iff (v := v) hx hy ha hk hv
  constructor
  · intro h
    have := V.1 ⟨(e 1 (by omega)).1 (h 1 (by omega) (by omega)), (e 2 (by omega)).1 (h 2 (by omega) (by omega)),
      (e 3 (by omega)).1 (h 3 (by omega) (by omega)), (e 4 (by omega)).1 (h 4 (by omega) (by omega)),
      (e 5 (by omega)).1 (h 5 (by omega) (by omega)), (e 6 (by omega)).1 (h 6 (by omega) (by omega))⟩
    omega
  · intro h v h1 h6
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := V.2 (by omega)
    rw [e v (by omega)]
    interval_cases v <;> assumption

/-- A három kivételes kezdésnél is kimarad a 7. -/
lemma het_kimarad (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x = 1 ∧ y = 1 ∨ x = 1 ∧ y = 2 ∨ x = 3 ∧ y = 1) : ¬ P x y 1 2 7 := by
  rw [P_iff hx hy le_rfl (by norm_num) le_rfl]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **A hetes a plafon:** bármilyen pozitív egész kezdőpárral, bármely fémes szabállyal és bármely szorzóval
az első kimaradó szám legfeljebb 7. -/
theorem legfeljebb_het (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) {m : ℕ}
    (h : Elso (P x y a k) m) : m ≤ 7 := by
  by_contra c
  obtain ⟨rfl, rfl, s⟩ := (hatig_iff hx hy ha hk).1 fun v h1 h6 => h.2.1 v h1 (by omega)
  exact het_kimarad hx hy s (h.2.1 7 (by omega) (by omega))

/-- **A plafont csak a Fibonacci-szabály éri el, és csak kettőzéssel.** -/
theorem het_iff (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    Elso (P x y a k) 7 ↔ a = 1 ∧ k = 2 ∧ (x = 1 ∧ y = 1 ∨ x = 1 ∧ y = 2 ∨ x = 3 ∧ y = 1) := by
  constructor
  · intro h
    exact (hatig_iff hx hy ha hk).1 fun v h1 h6 => h.2.1 v h1 (by omega)
  · intro h
    refine ⟨by norm_num, fun v h1 h7 => (hatig_iff hx hy ha hk).2 h v h1 (by omega), ?_⟩
    obtain ⟨rfl, rfl, s⟩ := h
    exact het_kimarad hx hy s

/-! ### A 0, 1 kezdésű sor: a teljes táblázat -/

/-- A fémes szabály sora, 0, 1 kezdéssel. -/
def U (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * U a (n + 1) + U a n

lemma U_eq (a : ℕ) : ∀ n, U a (n + 1) = G 1 a a n
  | 0 => rfl
  | 1 => by show a * 1 + 0 = a; omega
  | n + 2 => by
    show a * U a (n + 2) + U a (n + 1) = a * G 1 a a (n + 1) + G 1 a a n
    rw [U_eq a n, U_eq a (n + 1)]

/-- A diagram családja: v az U(n) vagy a k·U(n) számok közé tartozik, n ≥ 1. -/
def Piller (a k v : ℕ) : Prop := ∃ n, 1 ≤ n ∧ (U a n = v ∨ k * U a n = v)

lemma piller_iff (a k v : ℕ) : Piller a k v ↔ P 1 a a k v := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨n, by rwa [U_eq] at h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, by omega, by rwa [U_eq]⟩

/-- Az első kimaradó szám táblázata. -/
def elso (a k : ℕ) : ℕ :=
  if a = 1 then (if k = 2 then 7 else if k = 4 then 6 else 4)
  else if a = 2 then (if k = 3 then 4 else 3)
  else if a = 3 then (if k = 2 then 4 else 2)
  else (if k = 2 then 3 else 2)

set_option maxRecDepth 100000 in
lemma veges_tabla : ∀ a ∈ List.range 9, ∀ k ∈ List.range 9, 1 ≤ a → 1 ≤ k →
    (∀ v ∈ List.range (elso a k), 1 ≤ v → PF 1 a a k v) ∧ ¬ PF 1 a a k (elso a k) := by
  decide +kernel

lemma elso_cap (a k : ℕ) : elso (min a 8) (min k 8) = elso a k := by
  unfold elso; split_ifs <;> omega

lemma elso_le (a k : ℕ) : 2 ≤ elso a k ∧ elso a k ≤ 7 := by unfold elso; split_ifs <;> omega

/-- **A teljes táblázat:** minden a ≥ 1 szabályra és k ≥ 1 szorzóra megvan az első kimaradó szám. -/
theorem tabla (ha : 1 ≤ a) (hk : 1 ≤ k) : Elso (Piller a k) (elso a k) := by
  have T := veges_tabla (min a 8) (List.mem_range.2 (by omega)) (min k 8) (List.mem_range.2 (by omega))
    (by omega) (by omega)
  rw [elso_cap] at T
  have B := elso_le a k
  have e : ∀ v, v ≤ 7 → (Piller a k v ↔ PF 1 (min a 8) (min a 8) (min k 8) v) := fun v hv => by
    rw [piller_iff, P_iff le_rfl ha ha hk hv]; norm_num
  exact ⟨by omega, fun v h1 h2 => (e v (by omega)).2 (T.1 v (List.mem_range.2 h2) h1),
    fun h => T.2 ((e _ B.2).1 h)⟩

/-- **A hetes visszaadja a szabályt és a szorzót is:** az első kimaradó szám pontosan akkor 7,
ha a = 1 (Fibonacci) és k = 2 (kettőzés). -/
theorem hetes (ha : 1 ≤ a) (hk : 1 ≤ k) : Elso (Piller a k) 7 ↔ a = 1 ∧ k = 2 := by
  constructor
  · intro h
    have := elso_egy h (tabla ha hk)
    unfold elso at this; split_ifs at this <;> omega
  · rintro ⟨rfl, rfl⟩; exact tabla le_rfl (by norm_num)

/-- **A többi érték közül csak a hatos ilyen:** pontosan a = 1, k = 4. -/
theorem hatos (ha : 1 ≤ a) (hk : 1 ≤ k) : Elso (Piller a k) 6 ↔ a = 1 ∧ k = 4 := by
  constructor
  · intro h
    have := elso_egy h (tabla ha hk)
    unfold elso at this; split_ifs at this <;> omega
  · rintro ⟨rfl, rfl⟩; exact tabla le_rfl (by norm_num)

/-- **Általában egy szám nem elég:** a 2-t, a 3-at és a 4-et több pár is adja. -/
theorem nem_eleg : elso 3 1 = elso 4 1 ∧ elso 2 1 = elso 2 2 ∧ elso 1 1 = elso 1 3 := by decide

/-- **A diagram várja meg legtovább az első kimaradót:** minden más párnál szigorúan korábban jön. -/
theorem legkesobb (h : ¬ (a = 1 ∧ k = 2)) : elso a k < elso 1 2 := by
  unfold elso; split_ifs <;> omega

/-! ### A másik megfordítható előjel: x(n+2) = a·x(n+1) − x(n), a ≥ 3 -/

def T (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * T a (n + 1) - T a n

lemma T_no {a : ℤ} (ha : 3 ≤ a) : ∀ n, 0 ≤ T a n ∧ 2 * T a n + 1 ≤ T a (n + 1)
  | 0 => by simp [T]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := T_no ha n
    refine ⟨by omega, ?_⟩
    show 2 * T a (n + 1) + 1 ≤ a * T a (n + 1) - T a n
    nlinarith

lemma T_three {a : ℤ} (ha : 3 ≤ a) : ∀ n, 7 ≤ T a (n + 3)
  | 0 => by show 7 ≤ a * (a * 1 - 0) - 1; nlinarith
  | n + 1 => by have := T_no ha (n + 3); have := T_three ha n; show 7 ≤ T a (n + 3 + 1); omega

/-- **Mínusz előjelnél már 4-ig kimarad valami.** -/
theorem minusz {a k : ℤ} (ha : 3 ≤ a) (hk : 1 ≤ k) :
    ∃ v : ℤ, 1 ≤ v ∧ v ≤ 4 ∧ ¬ ∃ n, 1 ≤ n ∧ (T a n = v ∨ k * T a n = v) := by
  by_contra! c
  have key : ∀ v : ℤ, 1 ≤ v → v ≤ 4 → v = 1 ∨ v = a ∨ v = k := by
    intro v h1 h4
    obtain ⟨n, hn, h⟩ := c v h1 h4
    match n, hn with
    | 1, _ => simp only [T] at h; omega
    | 2, _ =>
      have e : T a 2 = a := by simp [T]
      rw [e] at h
      rcases h with h | h
      · omega
      · rcases eq_or_lt_of_le hk with r | r
        · rw [← r] at h; omega
        · nlinarith
    | n + 3, _ =>
      have := T_three ha n
      rcases h with h | h
      · omega
      · nlinarith
  have h2 := key 2 (by norm_num) (by norm_num)
  have h3 := key 3 (by norm_num) (by norm_num)
  have h4 := key 4 (by norm_num) (by norm_num)
  omega

end HetesMaximum

#print axioms HetesMaximum.hatig_iff
#print axioms HetesMaximum.legfeljebb_het
#print axioms HetesMaximum.het_iff
#print axioms HetesMaximum.tabla
#print axioms HetesMaximum.hetes
#print axioms HetesMaximum.hatos
#print axioms HetesMaximum.nem_eleg
#print axioms HetesMaximum.legkesobb
#print axioms HetesMaximum.minusz
