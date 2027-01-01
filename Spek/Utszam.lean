import Mathlib

/-!
# Útszám-tétel: utak a felépítő gráfban (Opus_R17, 2026-12-17/18)

A Zeckendorf-kódokat indexlistaként kezeljük: csökkenő sorrend, két szomszédos
index különbsége legalább 2, minden index legalább 2 (a v szám kódja az F(i)
tagok indexei). A felépítő gráf élei:

* összeadás-él: `l → a :: l` (új vezető tag, a ≥ fej + 2),
* lépés-él: `l → l.map (· + 1)` (kódeltolás, v ↦ S(v)).

Egy c kód elődjei tehát: a vezető tag elhagyása, és ha minden index ≥ 3,
a visszaléptetés. Az üres kódból (a 0-ból) c-be vezető utak száma
`P c`, a szokásos elődrekurzióval.

Fő tételek:
* `paths_turn`: az m-edik fordulat kódjaira (vezető index m ≥ 2) az utak
  számának összege 2^(m−2);
* `paths_single`: P([m]) = m − 1, azaz F(m)-be m − 1 út vezet;
* `paths_below`: a 0, …, F(k+2) − 1 számokba vezető utak összege 2^k;
* `paths_closed` (A): egy kód útszáma C(k + t − 2, t), ahol k a legkisebb index és
  t a tagszám (a közbülső indexektől nem függ);
* `paths_turn_depth` (B): az m-edik fordulat t tagú kódjaiba összesen C(m − 1, 2t − 1)
  út vezet (a Pascal-háromszög páratlan helyei; összegük 2^(m−2)).
* `path_gf_turn`, `path_mean_turn` (a cikk 13. következménye): a mélység szerinti
  generátorfüggvény, 2·Σ_s A(m, s+1) x^(2s+2) = x((1+x)^(m−1) − (1−x)^(m−1)) (z = x²), és
  4·Σ_t t·A(m, t) = (m + 1)·2^(m−2), azaz az utak szerinti átlagos mélység (m + 1)/4 (m ≥ 3).
(A) és (B): ChatGPT (Sol-6) levezetése, 2026-12-17; formalizálta Opus, 2026-12-18.

A felsorolás (`H`) pontosan az érvényes kódokat adja (`mem_H`), ismétlés nélkül
(`H_nodup`), és az m-edik fordulat kódjai pontosan az `m :: l`, l ∈ H 2 (m − 3)
listák (`lead_iff`). A kódok és a számok megfeleltetése Zeckendorf tétele.
Bizonyítás: S(m) = T(m − 3) + S(m − 1) (a vezető tag elhagyása, ill. a
visszaléptetés bijekciója), T(k + 1) = T(k) + S(k + 2); ebből S(m) = 2S(m − 1).
Csak a három alapaxióma.
-/

namespace Utszam

/-- `H lo k`: az érvényes kódok, amelyek minden indexe a [lo, lo + k − 1]
sávban van (a felső végről felsorolva). -/
def H (lo : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[], [lo]]
  | k + 2 => H lo (k + 1) ++ (H lo k).map (fun l => (lo + k + 1) :: l)

/-- Zeckendorf-feltétel: csökkenő indexek, két szomszédos különbsége legalább 2. -/
def Gap : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => y + 2 ≤ x ∧ Gap (y :: t)

lemma Gap_tail {x : ℕ} {t : List ℕ} (h : Gap (x :: t)) : Gap t := by
  match t, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

/-- Érvényes kód a sávban. -/
def Valid (lo k : ℕ) (l : List ℕ) : Prop :=
  Gap l ∧ ∀ x ∈ l, lo ≤ x ∧ x < lo + k

lemma map_sub_one_sum (c : List ℕ) (h : ∀ x ∈ c, 1 ≤ x) :
    (c.map (· - 1)).sum + c.length = c.sum := by
  induction c with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

/-- Az utak száma az üres kódból (a 0-ból) a c kódba. -/
def P : List ℕ → ℕ
  | [] => 1
  | (a :: l) =>
      P l + if h : (a :: l).all (3 ≤ ·) then P ((a :: l).map (· - 1)) else 0
termination_by c => c.sum + c.length
decreasing_by
  · simp only [List.sum_cons, List.length_cons]; omega
  · have h1 : ∀ x ∈ a :: l, 1 ≤ x := by
      intro x hx
      have := List.all_eq_true.mp h x hx
      simp at this; omega
    have := map_sub_one_sum (a :: l) h1
    simp only [List.length_map, List.length_cons] at this ⊢
    omega

lemma P_nil : P [] = 1 := by rw [P]

lemma P_cons (a : ℕ) (l : List ℕ) :
    P (a :: l) = P l + if (a :: l).all (3 ≤ ·) then P ((a :: l).map (· - 1)) else 0 := by
  rw [P]; split_ifs <;> rfl

/-! ## A felsorolás tulajdonságai -/

/-- Eltolás: a sáv eggyel feljebb = a kódok eggyel feljebb tolva. -/
lemma H_shift (lo : ℕ) : ∀ k, H (lo + 1) k = (H lo k).map (List.map (· + 1))
  | 0 => by simp [H]
  | 1 => by simp [H]
  | k + 2 => by
    rw [H, H, H_shift lo (k + 1), H_shift lo k, List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    simp; omega

/-- A sáv alsó indexét elhagyó szűrés: csak a ≥ lo + 1 indexű kódok maradnak. -/
lemma H_filter (lo : ℕ) : ∀ k,
    (H lo (k + 1)).filter (fun l => l.all (lo + 1 ≤ ·)) = H (lo + 1) k
  | 0 => by simp [H, List.filter_cons]
  | 1 => by simp [H, List.filter_cons]
  | k + 2 => by
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, H, List.filter_append, H_filter lo (k + 1)]
    rw [show H (lo + 1) (k + 2) = H (lo + 1) (k + 1) ++
      (H (lo + 1) k).map (fun l => (lo + 1 + k + 1) :: l) from rfl]
    congr 1
    rw [List.filter_map]
    have e : ((fun l : List ℕ => l.all (lo + 1 ≤ ·)) ∘ fun l => (lo + (k + 1) + 1) :: l)
        = fun l => l.all (lo + 1 ≤ ·) := by
      funext l; simp
    rw [e, H_filter lo k]
    apply List.map_congr_left
    intro l _
    simp; omega

lemma head_ge (x : ℕ) : ∀ t : List ℕ, Gap (x :: t) → ∀ y ∈ t, y + 2 ≤ x
  | [], _, y, hy => by simp at hy
  | z :: t, h, y, hy => by
    have h1 := h.1
    have h2 : Gap (z :: t) := h.2
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h1
    · have := head_ge z t h2 y hy; omega

/-- A felsorolás pontosan az érvényes kódokat adja. -/
lemma mem_H (lo : ℕ) : ∀ k (l : List ℕ), l ∈ H lo k ↔ Valid lo k l
  | 0, l => by
    simp only [H, List.mem_singleton, Valid]
    constructor
    · rintro rfl; simp [Gap]
    · rintro ⟨_, h⟩
      cases l with
      | nil => rfl
      | cons x _ => have := h x (by simp); omega
  | 1, l => by
    simp only [H, List.mem_cons, List.not_mem_nil, or_false, Valid]
    constructor
    · rintro (rfl | rfl) <;> simp [Gap]
    · rintro ⟨_, h⟩
      match l with
      | [] => left; rfl
      | [x] => right; have := h x (by simp); congr 1; omega
      | x :: y :: t =>
        exfalso
        have hx := h x (by simp); have hy := h y (by simp)
        rename_i hc
        have := hc.1
        omega
  | k + 2, l => by
    rw [H, List.mem_append, List.mem_map, mem_H lo (k + 1)]
    constructor
    · rintro (⟨hc, hb⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨hc, fun x hx => by have := hb x hx; omega⟩
      · rw [mem_H lo k] at ht
        obtain ⟨hc, hb⟩ := ht
        refine ⟨?_, ?_⟩
        · cases t with
          | nil => trivial
          | cons y t' =>
            refine ⟨?_, hc⟩
            have := hb y (by simp); omega
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := hb x hx; omega
    · rintro ⟨hc, hb⟩
      by_cases htop : lo + k + 1 ∈ l
      · right
        cases l with
        | nil => simp at htop
        | cons x t =>
          -- a csökkenő listában a legnagyobb index a fej
          have hx := hb x (by simp)
          have hxtop : x = lo + k + 1 := by
            simp only [List.mem_cons] at htop
            rcases htop with h | h
            · omega
            · have := head_ge x t hc _ h; omega
          subst hxtop
          refine ⟨t, ?_, rfl⟩
          rw [mem_H lo k]
          refine ⟨Gap_tail hc, fun y hy => ?_⟩
          have hy1 := hb y (by simp [hy])
          have : y + 2 ≤ lo + k + 1 := head_ge _ t hc y hy
          omega
      · left
        exact ⟨hc, fun x hx => by
          have := hb x hx
          have : x ≠ lo + k + 1 := fun h => htop (h ▸ hx)
          omega⟩

lemma sum_ite_filter {α : Type*} (L : List α) (p : α → Bool) (f : α → ℕ) :
    (L.map (fun l => if p l = true then f l else 0)).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => by_cases h : p a = true <;> simp [h, ih]

/-! ## Az összegek -/

/-- Az m = j + 2 vezető indexű kódokon (az m-edik fordulaton) az utak összege. -/
def S (j : ℕ) : ℕ := ((H 2 (j - 1)).map (fun l => P ((j + 2) :: l))).sum

/-- A ≤ k + 1 indexű kódokon (a 0-tól F(k+2) − 1-ig) az utak összege. -/
def T (k : ℕ) : ℕ := ((H 2 k).map P).sum

lemma P_lead (j : ℕ) (l : List ℕ) (_hl : l ∈ H 2 (j - 1)) :
    P ((j + 2) :: l) =
      P l + if l.all (3 ≤ ·) ∧ 1 ≤ j then P ((j + 1) :: l.map (· - 1)) else 0 := by
  rw [P_cons]
  congr 1
  by_cases hj : 1 ≤ j
  · simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, hj, and_true,
      show 3 ≤ j + 2 by omega, true_and, List.map_cons]
    split_ifs <;> simp [show j + 2 - 1 = j + 1 by omega]
  · simp [show j = 0 by omega]

lemma T_succ (k : ℕ) : T (k + 1) = T k + S k := by
  cases k with
  | zero => simp [T, S, H, P_cons, P_nil]
  | succ k =>
    simp only [T, S, H, List.map_append, List.sum_append, List.map_map]
    congr 1
    simp only [Function.comp_def, show k + 1 - 1 = k from rfl]
    congr 2
    funext l; congr 2; omega

lemma S_succ_succ (k : ℕ) : S (k + 2) = T (k + 1) + S (k + 1) := by
  have hsplit : S (k + 2) =
      ((H 2 (k + 1)).map P).sum +
      ((H 2 (k + 1)).map (fun l =>
        if l.all (3 ≤ ·) then P ((k + 3) :: l.map (· - 1)) else 0)).sum := by
    rw [S, show k + 2 - 1 = k + 1 from rfl, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro l hl
    rw [P_lead (k + 2) l (by simpa using hl)]
    simp
  rw [hsplit, T]
  congr 1
  rw [sum_ite_filter, show (fun l : List ℕ => l.all (3 ≤ ·)) = (fun l => l.all (2 + 1 ≤ ·)) from rfl,
    H_filter 2 k, H_shift 2 k, List.map_map, S, show k + 1 - 1 = k from rfl]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, List.map_map]
  congr 2
  · conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left; intro x _; simp

theorem paths_turn_aux : ∀ j, S j = 2 ^ j ∧ T j = 2 ^ j
  | 0 => by simp [S, T, H, P_cons, P_nil]
  | 1 => by simp [S, T, H, P_cons, P_nil]
  | k + 2 => by
    have ih1 := paths_turn_aux (k + 1)
    have ih0 := paths_turn_aux k
    refine ⟨?_, ?_⟩
    · rw [S_succ_succ, ih1.1, ih1.2]; ring
    · rw [T_succ, ih1.1, ih1.2]; ring

/-- A felsorolás ismétlés nélküli: az összeg valóban a kódok halmazán fut. -/
lemma H_nodup (lo : ℕ) : ∀ k, (H lo k).Nodup
  | 0 => by simp [H]
  | 1 => by simp [H]
  | k + 2 => by
    rw [H, List.nodup_append]
    refine ⟨H_nodup lo (k + 1), (H_nodup lo k).map (fun a b h => List.cons_injective h), ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    have := ((mem_H lo (k + 1) _).mp ha).2 (lo + k + 1) (by simp)
    omega

/-- Az m vezető indexű kódok (az m-edik fordulat, F(m) ≤ v < F(m+1)) pontosan
az `m :: l` alakú listák, l ∈ H 2 (m − 3). -/
lemma lead_iff (m : ℕ) (hm : 2 ≤ m) (l : List ℕ) :
    (Gap (m :: l) ∧ ∀ x ∈ m :: l, 2 ≤ x) ↔ l ∈ H 2 (m - 3) := by
  rw [mem_H]
  constructor
  · rintro ⟨hg, hb⟩
    refine ⟨Gap_tail hg, fun x hx => ⟨hb x (by simp [hx]), ?_⟩⟩
    have := head_ge m l hg x hx
    have := hb x (by simp [hx])
    omega
  · rintro ⟨hg, hb⟩
    refine ⟨?_, ?_⟩
    · cases l with
      | nil => trivial
      | cons y t =>
        refine ⟨?_, hg⟩
        have := hb y (by simp); omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hm
      · exact (hb x hx).1

/-- **Útszám-tétel.** Az m-edik fordulat kódjaiba (vezető index m ≥ 2) az üres
kódból összesen 2^(m−2) út vezet. -/
theorem paths_turn (m : ℕ) (hm : 2 ≤ m) :
    ((H 2 (m - 3)).map (fun l => P (m :: l))).sum = 2 ^ (m - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have := (paths_turn_aux j).1
  simpa [S, show j + 2 - 3 = j - 1 by omega] using this

/-- Az F(m) számba (a [m] kódba) pontosan m − 1 út vezet. -/
theorem paths_single : ∀ m, 2 ≤ m → P [m] = m - 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [P_cons, P_nil]
  | m + 3, _ => by
    rw [P_cons, P_nil]
    have ih := paths_single (m + 2) (by omega)
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq,
      show 3 ≤ m + 3 by omega, ite_true, List.map_cons, List.map_nil,
      show m + 3 - 1 = m + 2 by omega, ih]
    omega

/-- A ≤ k + 1 indexű kódokba (a 0, 1, …, F(k+2) − 1 számokba) vezető utak
összege 2^k. -/
theorem paths_below (k : ℕ) : ((H 2 k).map P).sum = 2 ^ k := (paths_turn_aux k).2

/-! ## A mélység szerinti (Pascal-)felbontás

ChatGPT (Sol-6) levezetése, 2026-12-17: egy kód útszáma csak a tagszámtól (t) és a
legkisebb indextől (k) függ, P = C(k + t − 2, t); az m-edik fordulat t tagú kódjaiba
összesen C(m − 1, 2t − 1) út vezet. -/

lemma Gap_ge_last : ∀ (l : List ℕ) (k : ℕ), Gap l → l.getLast? = some k → ∀ x ∈ l, k ≤ x
  | [], _, _, h, _, _ => by simp at h
  | [a], k, _, h, x, hx => by simp at h hx; omega
  | a :: b :: t, k, hg, h, x, hx => by
    have h' : (b :: t).getLast? = some k := by simpa [List.getLast?_cons_cons] using h
    have ih := Gap_ge_last (b :: t) k hg.2 h'
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := ih b (by simp); have := hg.1; omega
    · exact ih x (by simpa using hx)

lemma Gap_map_sub : ∀ l : List ℕ, Gap l → (∀ x ∈ l, 1 ≤ x) → Gap (l.map (· - 1))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: t, hg, h => by
    refine ⟨?_, Gap_map_sub (b :: t) hg.2 (fun x hx => h x (by simp [hx]))⟩
    have := hg.1; have := h b (by simp); simp; omega

/-- **(A)** Egy kód útszáma: P = C(k + t − 2, t), k a legkisebb index, t a tagszám. -/
theorem paths_closed : ∀ (k : ℕ) (l : List ℕ), l.getLast? = some k → Gap l →
    (∀ x ∈ l, 2 ≤ x) → P l = Nat.choose (k + l.length - 2) l.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t iht =>
    intro hlast hg h2
    have hk : 2 ≤ k := by
      have := Gap_ge_last _ k hg hlast; have hmem : k ∈ a :: t := by
        exact List.mem_of_getLast? hlast
      exact h2 k hmem
    rw [P_cons]
    -- a farok útszáma
    have htail : P t = Nat.choose (k + t.length - 2) t.length := by
      cases t with
      | nil => simp [P_nil]
      | cons b t' =>
        have hl : (b :: t').getLast? = some k := by
          simpa [List.getLast?_cons_cons] using hlast
        exact iht hl (Gap_tail hg) (fun x hx => h2 x (by simp [hx]))
    by_cases hk2 : k = 2
    · -- nincs visszaléptetés
      subst hk2
      have hno : ¬ ((a :: t).all (3 ≤ ·) = true) := by
        intro hall
        have := List.all_eq_true.mp hall 2 (List.mem_of_getLast? hlast)
        simp at this
      rw [ite_eq_right hno, htail]
      simp only [List.length_cons]
      have e1 : 2 + t.length - 2 = t.length := by omega
      have e2 : 2 + (t.length + 1) - 2 = t.length + 1 := by omega
      rw [e1, e2, Nat.choose_self, Nat.choose_self]
    · have hk3 : 3 ≤ k := by omega
      have hall : (a :: t).all (3 ≤ ·) = true := by
        apply List.all_eq_true.mpr
        intro x hx
        have := Gap_ge_last _ k hg hlast x hx
        simp; omega
      rw [ite_eq_left hall, htail]
      have hsh := ihk (k - 1) (by omega) ((a :: t).map (· - 1))
        (by rw [List.getLast?_map, hlast]; rfl)
        (Gap_map_sub _ hg (fun x hx => by have := h2 x hx; omega))
        (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          have := Gap_ge_last _ k hg hlast y hy; omega)
      rw [hsh]
      simp only [List.length_map, List.length_cons]
      have e1 : k - 1 + (t.length + 1) - 2 = k + t.length - 2 := by omega
      have e2 : k + (t.length + 1) - 2 = (k + t.length - 2) + 1 := by omega
      rw [e1, e2, Nat.choose_succ_succ]

/-- Mélység szerinti összeg az m = j + 2 vezető indexű kódokon (a t + 1 tagúakon). -/
def SD (j s : ℕ) : ℕ :=
  ((H 2 (j - 1)).map (fun l => if l.length = s then P ((j + 2) :: l) else 0)).sum

/-- Mélység szerinti összeg a ≤ k + 1 indexű kódokon (az s tagúakon). -/
def TD (k s : ℕ) : ℕ := ((H 2 k).map (fun l => if l.length = s then P l else 0)).sum

lemma TD_succ (k s : ℕ) : TD (k + 1) s = TD k s + (if s = 0 then 0 else SD k (s - 1)) := by
  cases k with
  | zero =>
    rcases s with _ | _ | s <;> simp [TD, SD, H, P_cons, P_nil]
  | succ k =>
    simp only [TD, SD, H, List.map_append, List.sum_append, List.map_map]
    congr 1
    rcases s with _ | s
    · simp [Function.comp_def]
    · simp only [Function.comp_def, List.length_cons, add_left_inj, Nat.add_sub_cancel,
        ite_eq_right (Nat.succ_ne_zero s), show k + 1 - 1 = k from rfl]
      congr 2; funext l
      rw [show 2 + k + 1 = k + 1 + 2 by omega]

lemma SD_succ_succ (k s : ℕ) :
    SD (k + 2) s = TD (k + 1) s + SD (k + 1) s := by
  have hsplit : SD (k + 2) s =
      ((H 2 (k + 1)).map (fun l => if l.length = s then P l else 0)).sum +
      ((H 2 (k + 1)).map (fun l => if l.all (3 ≤ ·) = true then
        (if l.length = s then P ((k + 3) :: l.map (· - 1)) else 0) else 0)).sum := by
    rw [SD, show k + 2 - 1 = k + 1 from rfl, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro l hl
    by_cases hs : l.length = s
    · rw [ite_eq_left hs, ite_eq_left hs, P_lead (k + 2) l (by simpa using hl)]
      by_cases ha : l.all (3 ≤ ·) = true <;> simp [ha, hs]
    · rw [ite_eq_right hs, ite_eq_right hs]; split_ifs <;> simp
  rw [hsplit, TD]
  congr 1
  rw [sum_ite_filter, show (fun l : List ℕ => l.all (3 ≤ ·)) = (fun l => l.all (2 + 1 ≤ ·)) from rfl,
    H_filter 2 k, H_shift 2 k, List.map_map, SD, show k + 1 - 1 = k from rfl]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, List.map_map, List.length_map]
  have hid : List.map ((· - 1) ∘ (· + 1)) l = l := by
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left; intro x _; simp
  rw [hid]

/-- **(B)**, a segédösszegekre: SD j s = C(j + 1, 2s + 1), TD k s = C(k + 1, 2s). -/
theorem pascal_aux : ∀ j, (∀ s, SD j s = Nat.choose (j + 1) (2 * s + 1)) ∧
    (∀ s, TD j s = Nat.choose (j + 1) (2 * s))
  | 0 => ⟨fun s => by
            rcases s with _ | s
            · simp [SD, H, P_cons, P_nil]
            · simp [SD, H]; rw [Nat.choose_eq_zero_of_lt (by omega)],
          fun s => by
            rcases s with _ | s
            · simp [TD, H, P_nil]
            · simp [TD, H]; rw [Nat.choose_eq_zero_of_lt (by omega)]⟩
  | 1 => ⟨fun s => by
            rcases s with _ | _ | s <;> simp [SD, H, P_cons, P_nil, Nat.choose_eq_zero_of_lt],
          fun s => by
            rcases s with _ | _ | s <;> simp [TD, H, P_cons, P_nil, Nat.choose_eq_zero_of_lt]⟩
  | k + 2 => by
    have ih1 := pascal_aux (k + 1)
    refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [SD_succ_succ, ih1.1 s, ih1.2 s, show k + 2 + 1 = (k + 2) + 1 from rfl,
        Nat.choose_succ_succ (k + 2) (2 * s), show k + 1 + 1 = k + 2 from rfl]
    · rw [TD_succ (k + 1) s, ih1.2 s]
      rcases s with _ | s
      · simp
      · rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, ih1.1 s,
          show 2 * (s + 1) = (2 * s + 1) + 1 by ring, show k + 2 + 1 = (k + 2) + 1 from rfl,
          Nat.choose_succ_succ (k + 2) (2 * s + 1), show k + 1 + 1 = k + 2 from rfl, add_comm]

/-- **(B) Mélység szerinti útszám-tétel.** Az m-edik fordulat (m ≥ 2) t tagú kódjaiba
(t ≥ 1) összesen C(m − 1, 2t − 1) út vezet. -/
theorem paths_turn_depth (m t : ℕ) (hm : 2 ≤ m) (ht : 1 ≤ t) :
    ((H 2 (m - 3)).map (fun l => if (m :: l).length = t then P (m :: l) else 0)).sum
      = Nat.choose (m - 1) (2 * t - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have := (pascal_aux j).1 s
  simp only [SD] at this
  rw [show j + 2 - 3 = j - 1 by omega]
  simp only [List.length_cons, add_left_inj, show j + 2 - 1 = j + 1 by omega,
    show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
  exact this

/-! ## A 13. következmény: generátorfüggvény és átlagos mélység -/

open Finset in
lemma sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ N,
    ∑ k ∈ range (2 * N), f k = ∑ s ∈ range N, (f (2 * s) + f (2 * s + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_split f N,
      sum_range_succ, add_assoc]

open Finset in
lemma sum_extend {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) (hg : ∀ k, n < k → g k = 0) :
    ∑ k ∈ range (n + 1), g k = ∑ k ∈ range (2 * (n + 1)), g k :=
  Finset.sum_subset (by intro k hk; simp only [mem_range] at *; omega)
    (by intro k _ hk; simp only [mem_range, not_lt] at hk; exact hg k (by omega))

open Finset in
/-- **13. következmény, generátorfüggvény** (z = x² helyettesítéssel):
2 · Σ_s C(n, 2s+1) x^(2s+2) = x · ((1 + x)^n − (1 − x)^n). -/
theorem path_gf {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    2 * ∑ s ∈ range (n + 1), (n.choose (2 * s + 1) : R) * x ^ (2 * s + 2)
      = x * ((1 + x) ^ n - (1 - x) ^ n) := by
  have h1 : (1 + x) ^ n = ∑ k ∈ range (n + 1), (n.choose k : R) * x ^ k := by
    rw [add_comm, add_pow]; apply sum_congr rfl; intro k _; simp; ring
  have h2 : (1 - x) ^ n = ∑ k ∈ range (n + 1), (n.choose k : R) * (-x) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]; apply sum_congr rfl; intro k _; simp; ring
  rw [h1, h2, ← sum_sub_distrib,
    sum_extend n (fun k => (n.choose k : R) * x ^ k - (n.choose k : R) * (-x) ^ k)
      (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk]),
    sum_split, mul_sum, mul_sum]
  apply sum_congr rfl
  intro s _
  have e1 : (-x) ^ (2 * s) = x ^ (2 * s) := Even.neg_pow ⟨s, by ring⟩ x
  have e2 : (-x) ^ (2 * s + 1) = -x ^ (2 * s + 1) := Odd.neg_pow ⟨s, rfl⟩ x
  rw [e1, e2]; ring

open Finset in
lemma alt_mul_choose (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), ((-1) ^ k * (k * n.choose k : ℕ) : ℤ) = 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  have hz := Int.alternating_sum_range_choose (n := n')
  rw [ite_eq_right (by omega)] at hz
  have : ∀ j ∈ range (n' + 1), ((-1) ^ (j + 1) * (((j + 1) * (n' + 1).choose (j + 1) : ℕ) : ℤ))
      = -((n' + 1 : ℤ) * ((-1) ^ j * (n'.choose j : ℤ))) := by
    intro j _
    have := Nat.add_one_mul_choose_eq n' j
    have h' : ((j + 1) * (n' + 1).choose (j + 1) : ℕ) = (n' + 1) * n'.choose j := by
      rw [this]; ring
    rw [h']; push_cast; ring
  rw [sum_congr rfl this, sum_neg_distrib, ← mul_sum, hz]; simp

open Finset in
/-- **13. következmény, átlag:** 4 · Σ_s (s+1) C(n, 2s+1) = (n + 2) · 2^(n−1), n ≥ 2. -/
theorem path_mean (n : ℕ) (hn : 2 ≤ n) :
    4 * ∑ s ∈ range (n + 1), (s + 1) * n.choose (2 * s + 1) = (n + 2) * 2 ^ (n - 1) := by
  have key : ∑ k ∈ range (n + 1), (((k + 1) * n.choose k : ℕ) : ℤ) * (1 - (-1) ^ k)
      = 4 * ∑ s ∈ range (n + 1), (((s + 1) * n.choose (2 * s + 1) : ℕ) : ℤ) := by
    rw [sum_extend n (fun k => (((k + 1) * n.choose k : ℕ) : ℤ) * (1 - (-1) ^ k))
      (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk]), sum_split, mul_sum]
    apply sum_congr rfl
    intro s _
    have e1 : ((-1 : ℤ)) ^ (2 * s) = 1 := by rw [pow_mul]; simp
    have e2 : ((-1 : ℤ)) ^ (2 * s + 1) = -1 := by rw [pow_succ, e1]; simp
    rw [e1, e2]; push_cast; ring
  have hsum : ∑ k ∈ range (n + 1), (((k + 1) * n.choose k : ℕ) : ℤ)
      = (n * 2 ^ (n - 1) : ℕ) + (2 ^ n : ℕ) := by
    rw [← Nat.sum_range_mul_choose, ← Nat.sum_range_choose]; push_cast
    rw [← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  have halt : ∑ k ∈ range (n + 1), (((k + 1) * n.choose k : ℕ) : ℤ) * (-1) ^ k = 0 := by
    have h1 := alt_mul_choose n hn
    have h2 := Int.alternating_sum_range_choose (n := n)
    rw [ite_eq_right (by omega)] at h2
    rw [← add_zero (0 : ℤ)]
    nth_rewrite 1 [← h1]; rw [← h2, ← sum_add_distrib]
    apply sum_congr rfl; intro k _; push_cast; ring
  have hfin : (4 * ∑ s ∈ range (n + 1), (((s + 1) * n.choose (2 * s + 1) : ℕ) : ℤ))
      = (((n + 2) * 2 ^ (n - 1) : ℕ) : ℤ) := by
    rw [← key]
    have : ∑ k ∈ range (n + 1), (((k + 1) * n.choose k : ℕ) : ℤ) * (1 - (-1) ^ k)
        = ∑ k ∈ range (n + 1), (((k + 1) * n.choose k : ℕ) : ℤ)
          - ∑ k ∈ range (n + 1), (((k + 1) * n.choose k : ℕ) : ℤ) * (-1) ^ k := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro k _; ring
    rw [this, hsum, halt]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  exact_mod_cast hfin

open Finset in
/-- A 13. következmény az m-edik fordulat útjaira (SD (m − 2) s = A(m, s + 1)):
generátorfüggvény. -/
theorem path_gf_turn {R : Type*} [CommRing R] (m : ℕ) (hm : 2 ≤ m) (x : R) :
    2 * ∑ s ∈ range m, (SD (m - 2) s : R) * x ^ (2 * s + 2)
      = x * ((1 + x) ^ (m - 1) - (1 - x) ^ (m - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega, ← path_gf n x]
  congr 1
  apply sum_congr rfl; intro s _
  rw [(pascal_aux (n + 1 - 2)).1 s, show n + 1 - 2 + 1 = n by omega]

open Finset in
/-- A 13. következmény az m-edik fordulat útjaira: 4 · Σ_t t · A(m, t) = (m + 1) · 2^(m−2),
azaz az utak szerinti átlagos mélység (m + 1)/4 (m ≥ 3; az összes út 2^(m−2)). -/
theorem path_mean_turn (m : ℕ) (hm : 3 ≤ m) :
    4 * ∑ s ∈ range m, (s + 1) * SD (m - 2) s = (m + 1) * 2 ^ (m - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := path_mean n (by omega)
  rw [show n + 1 - 2 = n - 1 by omega, show n + 1 + 1 = n + 2 by omega]
  rw [← this]
  congr 2
  funext s
  rw [(pascal_aux (n - 1)).1 s, show n - 1 + 1 = n by omega]

end Utszam

-- Ellenőrzés (a check-szkript táblájával): m = 2…12
#eval (List.range 11).map (fun i => ((Utszam.H 2 (i + 2 - 3)).map (fun l => Utszam.P ((i + 2) :: l))).sum)
#eval (List.range 11).map (fun i => Utszam.P [i + 2])
#print axioms Utszam.paths_turn
#print axioms Utszam.paths_single
#print axioms Utszam.lead_iff
#print axioms Utszam.H_nodup
#print axioms Utszam.paths_below
#print axioms Utszam.paths_closed
#print axioms Utszam.paths_turn_depth
#print axioms Utszam.path_gf_turn
#print axioms Utszam.path_mean_turn
