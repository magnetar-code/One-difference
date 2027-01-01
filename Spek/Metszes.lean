/-
A kereszteződések száma: az invariáns és a pillérek.
A gondolat (ahol a vonalak keresztezik egymást, ott sűrűsödik az anyag): Molnár Gábor, 2026. december 27.
A tétel és a formalizálás: Opus (Anthropic).

Egy állapot (x, y) = (következő tag, mostani tag). Ugyanez egy zárt egyenes a tóruszon, amely x-szer kerüli meg az
egyik, y-szor a másik irányt. Két ilyen egyenes metszésszáma a determináns: cr. (Hogy ez a tényleges metszéspontok
előjeles száma, az tankönyvi; itt a determinánsról van szó.)
-/
import Mathlib
import Spek.HetesMaximum

namespace Metszes

/-- A szabály egy lépése. -/
def lep (a : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (a * v.1 + v.2, v.1)
/-- Metszésszám. -/
def cr (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1
/-- Az invariáns. -/
def Q (a : ℤ) (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - a * v.1 * v.2 - v.2 ^ 2
/-- A szabály sora 0, 1 kezdéssel. -/
def U (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * U a (n + 1) + U a n

variable (a : ℤ) (v w : ℤ × ℤ)

/-- **Az invariáns maga egy kereszteződés-szám:** egy állapot és a következő állapot metszésszáma. -/
theorem invarians_metszes : cr v (lep a v) = Q a v := by simp only [cr, lep, Q]; ring

/-- Önmagával nem metsződik. -/
theorem onmaga : cr v v = 0 := by simp only [cr]; ring

/-- Egy lépés a metszésszámot csak előjelben változtatja: a kereszteződések száma megmarad. -/
theorem megmarad : cr (lep a v) (lep a w) = -cr v w := by simp only [cr, lep]; ring

/-- Az n-edik lépés az első kettőből áll össze. -/
lemma lep_iter (n : ℕ) : (lep a)^[n + 1] v =
    (U a (n + 1) * (lep a v).1 + U a n * v.1, U a (n + 1) * (lep a v).2 + U a n * v.2) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [lep, U]
    ext <;> simp <;> ring

/-- **Főtétel.** Egy állapot és az n lépéssel későbbi állapot metszésszáma U(n)-szer az invariáns. -/
theorem fotetel (n : ℕ) : cr v ((lep a)^[n] v) = U a n * Q a v := by
  cases n with
  | zero => simp [U, onmaga]
  | succ n =>
    rw [lep_iter, ← invarians_metszes]
    simp only [cr]; ring

/-- Bárhol járunk, n lépés távolságra ugyanannyi a kereszteződés, csak az előjel vált. -/
theorem barhol (m n : ℕ) : cr ((lep a)^[m] v) ((lep a)^[m + n] v) = (-1) ^ m * (U a n * Q a v) := by
  induction m with
  | zero => simpa using fotetel a v n
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply',
      megmarad, ih]; ring

lemma U_nat (a : ℕ) : ∀ n, U a n = (HetesMaximum.U a n : ℤ)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp only [U, HetesMaximum.U, U_nat a n, U_nat a (n + 1)]; push_cast; ring

/-- v előáll kereszteződés-számként: az alapegyenes (1, 0) és egy n ≥ 1 lépéssel későbbi állapota,
egy vagy k példányban. -/
def Elo (a k v : ℕ) : Prop := ∃ n, 1 ≤ n ∧
  (cr (1, 0) ((lep a)^[n] (1, 0)) = v ∨ k * cr (1, 0) ((lep a)^[n] (1, 0)) = v)

/-- **A pillérek a lehetséges kereszteződés-számok.** A kimaradó számok azok, amelyek nem jönnek elő. -/
theorem piller (a k v : ℕ) : Elo a k v ↔ HetesMaximum.Piller a k v := by
  have e : ∀ n, cr (1, 0) ((lep a)^[n] (1, 0)) = (HetesMaximum.U a n : ℤ) := fun n => by
    rw [fotetel, U_nat]; simp [Q]
  simp only [Elo, HetesMaximum.Piller, e]
  exact_mod_cast Iff.rfl

/-- **A hetes kereszteződésben:** kettőzéssel 1-től 6-ig minden szám előjön kereszteződés-számként, a 7 az első,
amelyik nem; és ez csak a Fibonacci-lépésnél és a kettőzésnél van így. -/
theorem hetes {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    HetesMaximum.Elso (Elo a k) 7 ↔ a = 1 ∧ k = 2 := by
  rw [show Elo a k = HetesMaximum.Piller a k from funext fun v => propext (piller a k v)]
  exact HetesMaximum.hetes ha hk

/-- Négy aranylépés: három kereszteződés. -/
theorem harom : cr (1, 0) ((lep 1)^[4] (1, 0)) = 3 := by decide

end Metszes

#print axioms Metszes.invarians_metszes
#print axioms Metszes.megmarad
#print axioms Metszes.fotetel
#print axioms Metszes.barhol
#print axioms Metszes.piller
#print axioms Metszes.hetes
