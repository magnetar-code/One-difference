/-
Három pillérsor: a kilences és a tizenegyes plafon.
A kérdés (több pillérsor) a „One step” 5. változatának nyitott kérdése; a diagram és a kettőzés: Molnár Gábor.
A tétel és a kézi bizonyítás: Astra (ChatGPT, OpenAI), 2026. december 27.
A formalizálás: Opus (Claude, Anthropic), 2026. december 27. A gépi bizonyítás más úton megy, mint a kézi:
levágás 12-nél, aztán véges ellenőrzés.

Pillér: G(n), k·G(n) vagy l·G(n), ahol G(n+2) = a·G(n+1) + G(n).
-/
import Spek.HetesMaximum

namespace HaromPiller
open HetesMaximum

variable {x y a k l : ℕ}

/-- v pillér három sorral. -/
def P3 (x y a k l v : ℕ) : Prop := ∃ n, G x y a n = v ∨ k * G x y a n = v ∨ l * G x y a n = v

/-- A sor első n tagja listában. -/
def sor (a : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, x, y => x :: sor a n y (a * y + x)

lemma G_tol (x y a : ℕ) : ∀ n, G y (a * y + x) a n = G x y a (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show a * G y (a * y + x) a (n + 1) + G y (a * y + x) a n = a * G x y a (n + 2) + G x y a (n + 1)
    rw [G_tol x y a n, G_tol x y a (n + 1)]

lemma mem_sor (a v : ℕ) : ∀ n x y, v ∈ sor a n x y ↔ ∃ i, i < n ∧ G x y a i = v
  | 0, x, y => by simp [sor]
  | n + 1, x, y => by
    rw [sor, List.mem_cons, mem_sor a v n]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, h.symm⟩
      · exact ⟨i + 1, by omega, by rw [← G_tol]; exact h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl h.symm
      | succ i => exact Or.inr ⟨i, by omega, by rw [G_tol]; exact h⟩

/-- A sor 12-nél kisebb tagjai csak a 12-nél levágott adatoktól függnek. -/
lemma cap (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) {n : ℕ}
    (h : G x y a n ≤ 11 ∨ G (min x 12) (min y 12) (min a 12) n ≤ 11) :
    G (min x 12) (min y 12) (min a 12) n = G x y a n := by
  match n with
  | 0 => have h' : x ≤ 11 ∨ min x 12 ≤ 11 := h; show min x 12 = x; omega
  | 1 => have h' : y ≤ 11 ∨ min y 12 ≤ 11 := h; show min y 12 = y; omega
  | n + 2 =>
    have h1 := G_two hx hy ha n
    have h2 := G_two (x := min x 12) (y := min y 12) (a := min a 12) (by omega) (by omega) (by omega) n
    have e1 : a ≤ a * y := Nat.le_mul_of_pos_right _ hy
    have e2 : y ≤ a * y := Nat.le_mul_of_pos_left _ ha
    have e3 : min a 12 ≤ min a 12 * min y 12 := Nat.le_mul_of_pos_right _ (by omega)
    have e4 : min y 12 ≤ min a 12 * min y 12 := Nat.le_mul_of_pos_left _ (by omega)
    rw [show min x 12 = x by omega, show min y 12 = y by omega, show min a 12 = a by omega]

/-- A levágott sor listája. -/
def L (x y a : ℕ) : List ℕ := sor a 12 x y

/-- Véges alak. -/
def lefed (S : List ℕ) (k v : ℕ) : Bool := S.any fun g => k * g == v

lemma lefed_iff (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) {v : ℕ} (hv : v ≤ 11) :
    lefed (L (min x 12) (min y 12) (min a 12)) (min k 12) v = true ↔ ∃ n, k * G x y a n = v := by
  unfold lefed L
  rw [List.any_eq_true]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨n, -, rfl⟩ := (mem_sor _ _ _ _ _).1 hg
    have h := beq_iff_eq.1 h
    have p := G_pos (x := min x 12) (y := min y 12) (a := min a 12) (by omega) (by omega) n
    have e1 := Nat.le_mul_of_pos_right (min k 12) p
    have e2 := Nat.le_mul_of_pos_left (G (min x 12) (min y 12) (min a 12) n) (show 0 < min k 12 by omega)
    exact ⟨n, by rw [← cap hx hy ha (Or.inr (by omega)), ← h, show min k 12 = k by omega]⟩
  · rintro ⟨n, h⟩
    have p := G_pos (a := a) hx hy n
    have e1 := Nat.le_mul_of_pos_right k p
    have e2 := Nat.le_mul_of_pos_left (G x y a n) hk
    refine ⟨G x y a n, (mem_sor _ _ _ _ _).2 ⟨n, ?_, cap hx hy ha (Or.inl (by omega))⟩, ?_⟩
    · cases n with
      | zero => omega
      | succ n => have := G_index hx hy ha n; omega
    · rw [show min k 12 = k by omega, h]; exact beq_self_eq_true _

/-- Mindhárom sor lefedi az 1, …, m számokat. -/
def mind (S : List ℕ) (m k l : ℕ) : Bool :=
  (List.range m).all fun i => lefed S 1 (i + 1) || lefed S k (i + 1) || lefed S l (i + 1)

lemma mind_iff (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) {m : ℕ} (hm : m ≤ 11) :
    mind (L (min x 12) (min y 12) (min a 12)) m (min k 12) (min l 12) = true ↔
      ∀ v, 1 ≤ v → v ≤ m → P3 x y a k l v := by
  have key : ∀ v, v ≤ 11 → ((lefed (L (min x 12) (min y 12) (min a 12)) 1 v ||
      lefed (L (min x 12) (min y 12) (min a 12)) (min k 12) v ||
      lefed (L (min x 12) (min y 12) (min a 12)) (min l 12) v) = true ↔ P3 x y a k l v) := by
    intro v hv
    have h1 := lefed_iff (k := 1) hx hy ha le_rfl hv
    rw [show min 1 12 = 1 from rfl] at h1
    rw [Bool.or_eq_true, Bool.or_eq_true, h1, lefed_iff hx hy ha hk hv, lefed_iff hx hy ha hl hv]
    simp only [one_mul, P3, exists_or, or_assoc]
  unfold mind
  rw [List.all_eq_true]
  constructor
  · intro h v h1 h2
    have := h (v - 1) (List.mem_range.2 (by omega))
    rw [show v - 1 + 1 = v by omega] at this
    exact (key v (by omega)).1 this
  · intro h i hi
    have hi := List.mem_range.1 hi
    exact (key (i + 1) (by omega)).2 (h (i + 1) (by omega) (by omega))

/-- Gyors keresés: az alapsor első hézagát k-nak vagy l-nek kell betöltenie. -/
def elsoHezag (S : List ℕ) : ℕ := ((List.range 12).find? fun i => !lefed S 1 (i + 1)).getD 12 + 1

def jo (S : List ℕ) (m : ℕ) (j : Bool) : Bool :=
  (List.range 12).all fun k => !lefed S (k + 1) (elsoHezag S) ||
    (List.range 12).all fun l => !mind S m (k + 1) (l + 1) ||
      (j && ((k + 1 == 2 && l + 1 == 7) || (k + 1 == 7 && l + 1 == 2)))

set_option maxRecDepth 1000000 in
lemma veges_szabad : ((List.range 12).all fun x => (List.range 12).all fun y => (List.range 12).all fun a =>
    decide (elsoHezag (L (x + 1) (y + 1) (a + 1)) ≤ 10) &&
    jo (L (x + 1) (y + 1) (a + 1)) 10 (x + 1 == 3 && y + 1 == 1 && a + 1 == 1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
lemma veges_szokasos : ((List.range 12).all fun a =>
    decide (elsoHezag (L 1 (a + 1) (a + 1)) ≤ 8) &&
    jo (L 1 (a + 1) (a + 1)) 8 (a + 1 == 1)) = true := by
  decide +kernel

lemma hezag_nem (S : List ℕ) (h : elsoHezag S ≤ 12) : lefed S 1 (elsoHezag S) = false := by
  unfold elsoHezag at h ⊢
  cases e : (List.range 12).find? fun i => !lefed S 1 (i + 1) with
  | none => rw [e] at h; simp at h
  | some i => have := List.find?_some e; simpa using this

lemma mind_csere (S : List ℕ) (m k l : ℕ) : mind S m k l = mind S m l k := by
  unfold mind; congr 1; funext i; rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (lefed S k _)]

/-- A gyors keresés helyes. -/
lemma jo_helyes {S : List ℕ} {m : ℕ} {j : Bool} (hm : m ≤ 11) (h1 : elsoHezag S ≤ m) (h : jo S m j = true)
    {k l : ℕ} (hk : 1 ≤ k ∧ k ≤ 12) (hl : 1 ≤ l ∧ l ≤ 12) (H : mind S m k l = true) :
    j = true ∧ (k = 2 ∧ l = 7 ∨ k = 7 ∧ l = 2) := by
  have p : 1 ≤ elsoHezag S := by unfold elsoHezag; omega
  have step : ∀ k l, 1 ≤ k ∧ k ≤ 12 → 1 ≤ l ∧ l ≤ 12 → mind S m k l = true →
      lefed S k (elsoHezag S) = true → j = true ∧ (k = 2 ∧ l = 7 ∨ k = 7 ∧ l = 2) := by
    intro k l hk hl H hh
    have a1 := List.all_eq_true.1 h (k - 1) (List.mem_range.2 (by omega))
    rw [show k - 1 + 1 = k by omega, hh] at a1
    simp only [Bool.not_true, Bool.false_or] at a1
    have a2 := List.all_eq_true.1 a1 (l - 1) (List.mem_range.2 (by omega))
    rw [show l - 1 + 1 = l by omega, H] at a2
    simpa using a2
  have c := List.all_eq_true.1 H (elsoHezag S - 1) (List.mem_range.2 (by omega))
  rw [show elsoHezag S - 1 + 1 = elsoHezag S by omega, hezag_nem S (by omega), Bool.false_or,
    Bool.or_eq_true] at c
  rcases c with c | c
  · exact step k l hk hl H c
  · have := step l k hl hk (by rw [mind_csere]; exact H) c
    tauto

/-- **Szabad kezdéssel 1-től 10-ig** pontosan akkor nem marad ki semmi, ha a szabály a Fibonacci-szabály,
a kezdőpár (3,1), a két szorzó pedig a 2 és a 7. -/
theorem tizig_iff (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∀ v, 1 ≤ v → v ≤ 10 → P3 x y a k l v) ↔
      a = 1 ∧ x = 3 ∧ y = 1 ∧ (k = 2 ∧ l = 7 ∨ k = 7 ∧ l = 2) := by
  rw [← mind_iff hx hy ha hk hl (by norm_num)]
  constructor
  · intro H
    have V := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 veges_szabad
      (min x 12 - 1) (List.mem_range.2 (by omega))) (min y 12 - 1) (List.mem_range.2 (by omega)))
      (min a 12 - 1) (List.mem_range.2 (by omega))
    rw [show min x 12 - 1 + 1 = min x 12 by omega, show min y 12 - 1 + 1 = min y 12 by omega,
      show min a 12 - 1 + 1 = min a 12 by omega, Bool.and_eq_true, decide_eq_true_eq] at V
    have R := jo_helyes (by norm_num) V.1 V.2 (by omega) (by omega) H
    simp only [Bool.and_eq_true, beq_iff_eq] at R
    omega
  · rintro ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide +kernel

/-- **A szokásos 1, a, … kezdéssel 1-től 8-ig** pontosan akkor nem marad ki semmi, ha a = 1, és a két
szorzó a 2 és a 7. -/
theorem nyolcig_iff (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∀ v, 1 ≤ v → v ≤ 8 → P3 1 a a k l v) ↔ a = 1 ∧ (k = 2 ∧ l = 7 ∨ k = 7 ∧ l = 2) := by
  rw [← mind_iff le_rfl ha ha hk hl (by norm_num)]
  constructor
  · intro H
    have V := List.all_eq_true.1 veges_szokasos (min a 12 - 1) (List.mem_range.2 (by omega))
    rw [show min a 12 - 1 + 1 = min a 12 by omega, Bool.and_eq_true, decide_eq_true_eq] at V
    have R := jo_helyes (by norm_num) V.1 V.2 (by omega) (by omega) H
    simp only [beq_iff_eq] at R
    omega
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide +kernel

lemma nem_mind {m : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : m + 1 ≤ 11)
    (h : ∀ v, 1 ≤ v → v ≤ m → P3 x y a k l v)
    (c : mind (L (min x 12) (min y 12) (min a 12)) (m + 1) (min k 12) (min l 12) = false) :
    ¬ P3 x y a k l (m + 1) := by
  intro q
  have := (mind_iff hx hy ha hk hl hm).2 fun v h1 h2 => by
    rcases Nat.lt_or_ge v (m + 1) with e | e
    · exact h v h1 (by omega)
    · rwa [show v = m + 1 by omega]
  rw [c] at this; exact Bool.false_ne_true this

/-- **A tizenegyes plafon:** bármilyen pozitív egész kezdőpárral, bármely fémes szabállyal és bármely két
szorzóval az első kimaradó szám legfeljebb 11, és pontosan akkor 11, ha a szabály a Fibonacci-szabály,
a kezdőpár (3,1), a szorzók a 2 és a 7. -/
theorem szabad (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∀ m, Elso (P3 x y a k l) m → m ≤ 11) ∧
    (Elso (P3 x y a k l) 11 ↔ a = 1 ∧ x = 3 ∧ y = 1 ∧ (k = 2 ∧ l = 7 ∨ k = 7 ∧ l = 2)) := by
  have T := tizig_iff hx hy ha hk hl
  have N : (∀ v, 1 ≤ v → v ≤ 10 → P3 x y a k l v) → ¬ P3 x y a k l 11 := fun h =>
    nem_mind hx hy ha hk hl (by norm_num) h (by
      obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.1 h <;> decide +kernel)
  refine ⟨fun m h => ?_, fun h => T.1 fun v h1 h2 => h.2.1 v h1 (by omega), fun h => ?_⟩
  · by_contra c
    exact N (fun v h1 h2 => h.2.1 v h1 (by omega)) (h.2.1 11 (by omega) (by omega))
  · exact ⟨by norm_num, fun v h1 h2 => T.2 h v h1 (by omega), N (T.2 h)⟩

/-- A diagram családja három sorral, 0, 1 kezdéssel. -/
def Piller3 (a k l v : ℕ) : Prop := ∃ n, 1 ≤ n ∧ (U a n = v ∨ k * U a n = v ∨ l * U a n = v)

lemma piller3_iff (a k l v : ℕ) : Piller3 a k l v ↔ P3 1 a a k l v := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨n, by rwa [U_eq] at h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, by omega, by rwa [U_eq]⟩

/-- **A kilences plafon:** a 0, 1 kezdésű sorral, bármely fémes szabállyal és bármely két szorzóval az első
kimaradó szám legfeljebb 9, és pontosan akkor 9, ha a = 1 (Fibonacci), és a szorzók a 2 és a 7. -/
theorem szokasos (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∀ m, Elso (Piller3 a k l) m → m ≤ 9) ∧
    (Elso (Piller3 a k l) 9 ↔ a = 1 ∧ (k = 2 ∧ l = 7 ∨ k = 7 ∧ l = 2)) := by
  have e : Piller3 a k l = P3 1 a a k l := funext fun v => propext (piller3_iff a k l v)
  rw [e]
  have T := nyolcig_iff ha hk hl
  have N : (∀ v, 1 ≤ v → v ≤ 8 → P3 1 a a k l v) → ¬ P3 1 a a k l 9 := fun h =>
    nem_mind le_rfl ha ha hk hl (by norm_num) h (by
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.1 h <;> decide +kernel)
  refine ⟨fun m h => ?_, fun h => T.1 fun v h1 h2 => h.2.1 v h1 (by omega), fun h => ?_⟩
  · by_contra c
    exact N (fun v h1 h2 => h.2.1 v h1 (by omega)) (h.2.1 9 (by omega) (by omega))
  · exact ⟨by norm_num, fun v h1 h2 => T.2 h v h1 (by omega), N (T.2 h)⟩

/-- **A két plafon összekapcsolódik:** a harmadik sor szorzója az a szám, amely két sorral elsőként kimaradt. -/
theorem lanc : Elso (Piller 1 2) 7 ∧ Elso (Piller3 1 2 7) 9 :=
  ⟨(hetes le_rfl (by norm_num)).2 ⟨rfl, rfl⟩,
    (szokasos le_rfl (by norm_num) (by norm_num)).2.2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

end HaromPiller

#print axioms HaromPiller.szabad
#print axioms HaromPiller.szokasos
#print axioms HaromPiller.lanc
