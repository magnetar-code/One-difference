/-
A Pell-pilléróra: a fémes szabályok közül egyedül a = 2-nél csökken újra és újra a pillérek hézaga.
Észrevétel és számolás: Dotti (OpenAI), 2026. december 26. Formalizálás: Opus (Anthropic), 2026. december 26.
A kérdés Molnár Gábor lassulási kérdéséből nőtt ki.

U a : 0, 1, a, a²+1, …  (U(n+2) = a·U(n+1) + U(n)).
Pillér: pozitív U(n) vagy 2·U(n). q a pillérek növekvő felsorolása.
S k = q(k+1) − q k a k-adik hézag.
-/
import Mathlib

namespace PellPiller

/-- A fémes szabály sora. -/
def U (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * U a (n + 1) + U a n

@[simp] lemma U_zero (a : ℕ) : U a 0 = 0 := rfl
@[simp] lemma U_one (a : ℕ) : U a 1 = 1 := rfl
lemma U_step (a n : ℕ) : U a (n + 2) = a * U a (n + 1) + U a n := rfl

/-- A pillérek halmaza. -/
def Piller (a : ℕ) : Set ℕ := {v | 0 < v ∧ ∃ n, U a n = v ∨ 2 * U a n = v}

/-- A k-adik hézag. -/
def S (q : ℕ → ℕ) (k : ℕ) : ℤ := (q (k + 1) : ℤ) - q k

lemma U_pos {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : 0 < U a (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [U_step]
    have : 0 < a * U a (n + 1) := Nat.mul_pos ha ih
    omega

/-- **A három hézag** (Dotti): U(m) < 2U(m) < U(m+1) < 2U(m+1), a ≥ 2, m = n+1. -/
theorem harom_hezag {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    2 * U a (n + 1) = U a (n + 1) + U a (n + 1) ∧
    U a (n + 2) = 2 * U a (n + 1) + ((a - 2) * U a (n + 1) + U a n) ∧
    2 * U a (n + 2) = U a (n + 2) + U a (n + 2) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  refine ⟨by ring, ?_, by ring⟩
  rw [U_step, Nat.add_sub_cancel_left]; ring

/-! ### A felsorolások -/

/-- a ≥ 3: U(1), 2U(1), U(2), 2U(2), … -/
def p3 (a j : ℕ) : ℕ := if j % 2 = 0 then U a (j / 2 + 1) else 2 * U a (j / 2 + 1)
/-- a = 2: 1, majd U(2), 2U(2), U(3), 2U(3), … -/
def p2 (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j % 2 = 1 then U 2 (j / 2 + 2) else 2 * U 2 (j / 2 + 1)
/-- a = 1: 1, 2, majd F(4), 2F(3), F(5), 2F(4), … -/
def p1 (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j % 2 = 0 then U 1 (j / 2 + 3) else 2 * U 1 (j / 2 + 2)

lemma p3_even (a t : ℕ) : p3 a (2 * t) = U a (t + 1) := by simp [p3]
lemma p3_odd (a t : ℕ) : p3 a (2 * t + 1) = 2 * U a (t + 1) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [p3, h1, h2]

lemma p2_zero : p2 0 = 1 := rfl
lemma p2_odd (t : ℕ) : p2 (2 * t + 1) = U 2 (t + 2) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [p2, h1, h2]
lemma p2_even (t : ℕ) : p2 (2 * t + 2) = 2 * U 2 (t + 2) := by
  have h1 : (2 * t + 2) % 2 = 0 := by omega
  have h2 : (2 * t + 2) / 2 = t + 1 := by omega
  simp [p2, h1, h2]

lemma p1_zero : p1 0 = 1 := rfl
lemma p1_even (t : ℕ) : p1 (2 * t + 2) = U 1 (t + 4) := by
  have h1 : (2 * t + 2) % 2 = 0 := by omega
  have h2 : (2 * t + 2) / 2 = t + 1 := by omega
  simp [p1, h1, h2]
lemma p1_odd (t : ℕ) : p1 (2 * t + 1) = 2 * U 1 (t + 2) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [p1, h1, h2]

/-! ### A hézagok -/

lemma S3_even (a t : ℕ) : S (p3 a) (2 * t) = U a (t + 1) := by
  rw [S, p3_odd, p3_even]; push_cast; ring
lemma S3_odd (a t : ℕ) : S (p3 a) (2 * t + 1) = ((a : ℤ) - 2) * U a (t + 1) + U a t := by
  rw [S, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, p3_odd, p3_even, U_step]; push_cast; ring

lemma S2_zero : S p2 0 = 1 := by decide
lemma S2_odd (t : ℕ) : S p2 (2 * t + 1) = U 2 (t + 2) := by
  rw [S, p2_even, p2_odd]; push_cast; ring
lemma S2_even (t : ℕ) : S p2 (2 * t + 2) = U 2 (t + 1) := by
  rw [S, show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by ring, p2_odd, p2_even, U_step]; push_cast; ring

lemma S1_zero : S p1 0 = 1 := by decide
lemma S1_even (t : ℕ) : S p1 (2 * t + 2) = U 1 (t + 1) := by
  rw [S, show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by ring, p1_odd, p1_even,
    show U 1 (t + 1 + 2) = 1 * U 1 (t + 2) + U 1 (t + 1) from rfl,
    show U 1 (t + 4) = 1 * U 1 (t + 3) + U 1 (t + 2) from rfl,
    show U 1 (t + 3) = 1 * U 1 (t + 2) + U 1 (t + 1) from rfl]
  push_cast; ring
lemma S1_odd (t : ℕ) : S p1 (2 * t + 1) = U 1 (t + 1) := by
  rw [S, p1_even, p1_odd, U_step, U_step]; push_cast; ring

/-! ### Szigorú növekedés, és hogy pontosan a pillérek állnak a sorban -/

lemma mono_of_S {q : ℕ → ℕ} (h : ∀ k, 0 < S q k) : StrictMono q := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := h k; unfold S at this; omega

lemma p3_mono {a : ℕ} (ha : 3 ≤ a) : StrictMono (p3 a) := by
  refine mono_of_S fun k => ?_
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · rw [S3_even]; exact_mod_cast U_pos (by omega) t
  · rw [S3_odd]
    have h : (0 : ℤ) < U a (t + 1) := by exact_mod_cast U_pos (by omega) t
    have h2 : (3 : ℤ) ≤ a := by exact_mod_cast ha
    have h3 : (0 : ℤ) ≤ U a t := by positivity
    nlinarith

lemma p2_mono : StrictMono p2 := by
  refine mono_of_S fun k => ?_
  rcases k with _ | k
  · rw [S2_zero]; norm_num
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [S2_odd]; exact_mod_cast U_pos (by omega) (t + 1)
    · rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, S2_even]; exact_mod_cast U_pos (by omega) t

lemma p1_mono : StrictMono p1 := by
  refine mono_of_S fun k => ?_
  rcases k with _ | k
  · rw [S1_zero]; norm_num
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [S1_odd]; exact_mod_cast U_pos (by omega) t
    · rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, S1_even]; exact_mod_cast U_pos (by omega) t

lemma p3_range {a : ℕ} (ha : 3 ≤ a) : Set.range (p3 a) = Piller a := by
  ext v; constructor
  · rintro ⟨j, rfl⟩
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · rw [p3_even]; exact ⟨U_pos (by omega) t, _, Or.inl rfl⟩
    · rw [p3_odd]; exact ⟨by have := U_pos (a := a) (by omega) t; omega, _, Or.inr rfl⟩
  · rintro ⟨hv, n, h⟩
    rcases n with _ | n
    · simp at h; omega
    · rcases h with rfl | rfl
      · exact ⟨2 * n, p3_even a n⟩
      · exact ⟨2 * n + 1, p3_odd a n⟩

lemma p2_range : Set.range p2 = Piller 2 := by
  ext v; constructor
  · rintro ⟨j, rfl⟩
    rcases j with _ | j
    · exact ⟨by decide, 1, Or.inl rfl⟩
    · rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · rw [p2_odd]; exact ⟨U_pos (by omega) (t + 1), _, Or.inl rfl⟩
      · rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, p2_even]
        exact ⟨Nat.mul_pos (by norm_num) (U_pos (by omega) (t + 1)), _, Or.inr rfl⟩
  · rintro ⟨hv, n, h⟩
    rcases n with _ | _ | n
    · simp at h; omega
    · rcases h with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rcases h with rfl | rfl
      · exact ⟨2 * n + 1, p2_odd n⟩
      · exact ⟨2 * n + 2, p2_even n⟩

lemma p1_range : Set.range p1 = Piller 1 := by
  ext v; constructor
  · rintro ⟨j, rfl⟩
    rcases j with _ | j
    · exact ⟨by decide, 1, Or.inl rfl⟩
    · rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · rw [p1_odd]
        exact ⟨Nat.mul_pos (by norm_num) (U_pos (by omega) (t + 1)), _, Or.inr rfl⟩
      · rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, p1_even]
        exact ⟨U_pos (by omega) (t + 3), _, Or.inl rfl⟩
  · rintro ⟨hv, n, h⟩
    rcases h with rfl | rfl
    · rcases n with _ | _ | _ | _ | n
      · simp at hv
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2 * n + 2, p1_even n⟩
    · rcases n with _ | _ | n
      · simp at hv
      · exact ⟨1, rfl⟩
      · exact ⟨2 * n + 1, p1_odd n⟩

/-! ### A tételek: q a pillérek tetszőleges növekvő felsorolása -/

variable {a : ℕ} {q : ℕ → ℕ}

/-- **Pell (a = 2): örök váltakozás.** A hézag pontosan a páratlan helyek után csökken. -/
theorem pell_valtakozas (hq : StrictMono q) (hr : Set.range q = Piller 2) (k : ℕ) :
    (Odd k → S q (k + 1) < S q k) ∧ (Even k → S q k < S q (k + 1)) := by
  obtain rfl : q = p2 := (hq.range_inj_of_wellFoundedLT p2_mono).1 (hr.trans p2_range.symm)
  have key : ∀ t, (U 2 (t + 1) : ℤ) < U 2 (t + 2) := fun t => by
    have := U_pos (a := 2) (by omega) t
    rw [U_step]; push_cast; have h : (0 : ℤ) ≤ U 2 t := by positivity
    have : (0 : ℤ) < U 2 (t + 1) := by exact_mod_cast this
    linarith
  constructor
  · rintro ⟨t, rfl⟩
    rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, S2_even, S2_odd]; exact key t
  · rintro ⟨t, rfl⟩
    rcases t with _ | t
    · decide
    · rw [show t + 1 + (t + 1) + 1 = 2 * (t + 1) + 1 by ring,
        show t + 1 + (t + 1) = 2 * t + 2 by ring, S2_even, S2_odd]
      exact (key t).trans (key (t + 1))

/-- **a ≥ 3:** a hézagok az elsőtől eltekintve szigorúan nőnek. -/
theorem femes_no (ha : 3 ≤ a) (hq : StrictMono q) (hr : Set.range q = Piller a) (k : ℕ) :
    S q k ≤ S q (k + 1) ∧ (1 ≤ k → S q k < S q (k + 1)) := by
  obtain rfl : q = p3 a := (hq.range_inj_of_wellFoundedLT (p3_mono ha)).1 (hr.trans (p3_range ha).symm)
  have h2 : (3 : ℤ) ≤ a := by exact_mod_cast ha
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · rw [S3_even, S3_odd]
    have h : (0 : ℤ) < U a (t + 1) := by exact_mod_cast U_pos (by omega) t
    have h3 : (0 : ℤ) ≤ U a t := by positivity
    refine ⟨by nlinarith, fun hk => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h4 : (0 : ℤ) < U a (s + 1) := by exact_mod_cast U_pos (by omega) s
    nlinarith
  · have h : (0 : ℤ) < U a (t + 1) := by exact_mod_cast U_pos (by omega) t
    have e : S (p3 a) (2 * t + 1) < S (p3 a) (2 * t + 1 + 1) := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, S3_even, S3_odd, U_step]; push_cast; linarith
    exact ⟨e.le, fun _ => e⟩

/-- **a = 1 (a Molnár-diagram):** a hézag soha nem csökken. -/
theorem diagram_nem_csokken (hq : StrictMono q) (hr : Set.range q = Piller 1) (k : ℕ) :
    S q k ≤ S q (k + 1) := by
  obtain rfl : q = p1 := (hq.range_inj_of_wellFoundedLT p1_mono).1 (hr.trans p1_range.symm)
  rcases k with _ | k
  · decide
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, S1_even, S1_odd]
    · rw [show 2 * t + 1 + 1 + 1 = 2 * (t + 1) + 1 by ring,
        show 2 * t + 1 + 1 = 2 * t + 2 by ring, S1_even, S1_odd, U_step]
      push_cast; have h : (0 : ℤ) ≤ U 1 t := by positivity
      linarith

/-- **Főtétel.** Minden a ≥ 1-re: van csökkenő hézag ⇔ a = 2. -/
theorem van_csokkenes_iff (ha : 1 ≤ a) (hq : StrictMono q) (hr : Set.range q = Piller a) :
    (∃ k, S q (k + 1) < S q k) ↔ a = 2 := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra h2
    rcases (by omega : a = 1 ∨ 3 ≤ a) with rfl | h3
    · exact absurd hk (not_lt.2 (diagram_nem_csokken hq hr k))
    · exact absurd hk (not_lt.2 (femes_no h3 hq hr k).1)
  · rintro rfl
    exact ⟨1, (pell_valtakozas hq hr 1).1 (by decide)⟩

/-- **Örökös csökkenés** (akármilyen messze van még csökkenő hézag) ⇔ a = 2. -/
theorem orokos_csokkenes_iff (ha : 1 ≤ a) (hq : StrictMono q) (hr : Set.range q = Piller a) :
    (∀ N, ∃ k, N ≤ k ∧ S q (k + 1) < S q k) ↔ a = 2 := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h 0
    exact (van_csokkenes_iff ha hq hr).1 ⟨k, hk⟩
  · rintro rfl N
    exact ⟨2 * N + 1, by omega, (pell_valtakozas hq hr _).1 ⟨N, rfl⟩⟩

/-- Ilyen felsorolás minden a ≥ 1-re van, tehát a tételek nem üresek. -/
theorem van_felsorolas (ha : 1 ≤ a) : ∃ q : ℕ → ℕ, StrictMono q ∧ Set.range q = Piller a := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | h3
  · exact ⟨p1, p1_mono, p1_range⟩
  · exact ⟨p2, p2_mono, p2_range⟩
  · exact ⟨p3 a, p3_mono h3, p3_range h3⟩

end PellPiller

#print axioms PellPiller.harom_hezag
#print axioms PellPiller.pell_valtakozas
#print axioms PellPiller.femes_no
#print axioms PellPiller.diagram_nem_csokken
#print axioms PellPiller.van_csokkenes_iff
#print axioms PellPiller.orokos_csokkenes_iff
#print axioms PellPiller.van_felsorolas
