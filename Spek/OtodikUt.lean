/-
  OtodikUt.lean
  Az ötödik út vissza a számhoz: a négy megfigyelő forgásszöge.

  Négy megfigyelő, bármely kettő között ugyanaz a γ. A két szomszédos háromszög forgásának kommutátora egy ψ szögű forgás
  (`NegyMegfigyelo.lean`). Kérdés: ha csak ψ-t ismerjük, visszakapjuk-e γ-t, és vele a szabályt?

    * tetszőleges γ-ra nem mindig: 120° és 180° között minden szöghöz két γ tartozik (`kettos`), 120°-ig egy (`kis_szog`);
    * az egész szabályokra, ahol γ = √(a²+4)/2, mindig igen: ψ egyértelműen megadja a-t (`otodik`).

  Miért: c = cos(ψ/2) előjellel A + B·√(a²+4) alakú, ahol A és B racionális, A < 0 és B > 0 (`alak`). Két ilyen szám
  soha nem egymás ellentettje, mert a racionális részeik összege negatív.

  A tétel és az első (kézi) bizonyítás, konjugálással: Dotti (ChatGPT, OpenAI), 2026-12-29. Ez a rövidebb, explicit
  együtthatós út, a racionális általánosítás és a gépi bizonyítás: Opus (Claude, Anthropic). A négy megfigyelő kérdése:
  Sol-6 (ChatGPT). Az egy különbség: Molnár Gábor.
-/
import Spek.NegyMegfigyelo
import Spek.KozosVisszafejtes

namespace OtodikUt

open NegyMegfigyelo Module Real

/-! ### 1. A c szám szigorúan csökken, és −1/2 meg 1 között mindent felvesz -/

noncomputable def f (r : ℝ) : ℝ := 1 - r ^ 4 * (1 + r / 2)

lemma ce_f {γ : ℝ} (hγ : 1 < γ) : ce γ = f ((γ - 1) / (γ + 1)) := by
  have h : γ + 1 ≠ 0 := by linarith
  rw [ce_eq hγ, f]; field_simp; ring

lemma f_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : f y < f x := by
  have h4 : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ h hx (by norm_num)
  have : x ^ 4 * (1 + x / 2) < y ^ 4 * (1 + y / 2) :=
    mul_lt_mul h4 (by linarith) (by positivity) (by positivity)
  unfold f; linarith

lemma r_mem {γ : ℝ} (hγ : 1 < γ) : 0 < (γ - 1) / (γ + 1) ∧ (γ - 1) / (γ + 1) < 1 :=
  ⟨div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩

theorem ce_csokken {x y : ℝ} (hx : 1 < x) (h : x < y) : ce y < ce x := by
  rw [ce_f hx, ce_f (hx.trans h)]
  apply f_lt (r_mem hx).1.le
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma ce_inj {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (h : ce x = ce y) : x = y := by
  rcases lt_trichotomy x y with k | k | k
  · exact absurd h (ce_csokken hx k).ne'
  · exact k
  · exact absurd h (ce_csokken hy k).ne

lemma ce_hatar {γ : ℝ} (hγ : 1 < γ) : -(1 / 2) < ce γ ∧ ce γ < 1 := by
  obtain ⟨h0, h1⟩ := r_mem hγ
  rw [ce_f hγ]
  have a := f_lt h0.le h1
  have b := f_lt le_rfl h0
  norm_num [f] at a b ⊢
  constructor <;> linarith

lemma ce_felveszi {t : ℝ} (h0 : -(1 / 2) < t) (h1 : t < 1) : ∃ γ, 1 < γ ∧ ce γ = t := by
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨r, ⟨r0, r1⟩, hr⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) c.continuousOn
    (show t ∈ Set.Ioo (f 1) (f 0) by constructor <;> norm_num [f] <;> linarith)
  have k : 0 < 1 - r := by linarith
  have g : 1 < (1 + r) / (1 - r) := by rw [lt_div_iff₀ k]; linarith
  refine ⟨_, g, ?_⟩
  rw [ce_f g, ← hr]; congr 1; field_simp; ring

/-! ### 2. Mit tud a szög tetszőleges γ-ra -/

lemma psi_iff {x y : ℝ} (hx : 1 < x) (hy : 1 < y) : psi x = psi y ↔ ce x = ce y ∨ ce x = -ce y := by
  rw [← abs_eq_abs]
  constructor
  · intro h
    refine Real.arccos_injOn ⟨by linarith [abs_nonneg (ce x)], (ce_abs hx).le⟩
      ⟨by linarith [abs_nonneg (ce y)], (ce_abs hy).le⟩ ?_
    unfold psi at h; linarith
  · intro h; rw [psi, psi, h]

/-- 120°-ig a szög egyértelműen megadja a sebességet. -/
theorem kis_szog {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (h : psi x = psi y) (k : psi x ≤ 2 * π / 3) : x = y := by
  have a : 1 / 2 ≤ |ce x| := by
    rw [← Real.cos_pi_div_three, ← Real.cos_arccos (by linarith [abs_nonneg (ce x)]) (ce_abs hx).le]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [Real.pi_pos])
    unfold psi at k; linarith
  have b : |ce x| = |ce y| := abs_eq_abs.mpr ((psi_iff hx hy).mp h)
  have pos : ∀ {z}, 1 < z → 1 / 2 ≤ |ce z| → 0 < ce z := fun {z} hz i => by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at i
    linarith [(ce_hatar hz).1]
  have px := pos hx a
  have py := pos hy (b ▸ a)
  rw [abs_of_pos px, abs_of_pos py] at b
  exact ce_inj hx hy b

/-- 120° és 180° között minden szöghöz két különböző sebesség tartozik. -/
theorem kettos {s : ℝ} (h0 : 2 * π / 3 < s) (h1 : s < π) : ∃ x y, 1 < x ∧ x < y ∧ psi x = s ∧ psi y = s := by
  have t0 : 0 < Real.cos (s / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have t1 : Real.cos (s / 2) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  have e : 2 * Real.arccos (Real.cos (s / 2)) = s := by
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; ring
  obtain ⟨x, hx, cx⟩ := ce_felveszi (t := Real.cos (s / 2)) (by linarith) (by linarith)
  obtain ⟨y, hy, cy⟩ := ce_felveszi (t := -Real.cos (s / 2)) (by linarith) (by linarith)
  refine ⟨x, y, hx, ?_, by rw [psi, cx, abs_of_pos t0, e], by rw [psi, cy, abs_neg, abs_of_pos t0, e]⟩
  by_contra n
  rcases (not_lt.mp n).lt_or_eq with k | k
  · have := ce_csokken hy k; linarith
  · rw [k] at cy; linarith

/-! ### 3. A szabályhoz tartozó sebesség: γ = √(q²+4)/2 -/

/-- c racionális része (negatív). -/
def A (q : ℚ) : ℚ := -(q^10 + 456*q^8 + 11520*q^6 + 104448*q^4 + 393216*q^2 + 524288) / (2 * q^10)
/-- c-ben a √(q²+4) együtthatója (pozitív). -/
def B (q : ℚ) : ℚ := (52*q^8 + 2560*q^6 + 33792*q^4 + 163840*q^2 + 262144) / (2 * q^10)

lemma A_neg {q : ℚ} (hq : 0 < q) : A q < 0 := by
  unfold A; apply div_neg_of_neg_of_pos <;> [skip; positivity]
  have : 0 < q^10 + 456*q^8 + 11520*q^6 + 104448*q^4 + 393216*q^2 + 524288 := by positivity
  linarith

lemma B_pos {q : ℚ} (hq : 0 < q) : 0 < B q := by unfold B; positivity

lemma egynel {q : ℝ} (hq : 0 < q) : 1 < √(q ^ 2 + 4) / 2 := by
  have : 2 < √(q ^ 2 + 4) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  linarith

/-- **A c szám alakja:** egy negatív racionális szám, plusz egy pozitív racionális szám szorozva √(q²+4)-gyel. -/
theorem alak {q : ℚ} (hq : 0 < q) : ce (√((q : ℝ) ^ 2 + 4) / 2) = A q + B q * √((q : ℝ) ^ 2 + 4) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [ce_eq (egynel hq')]
  have h2 : 2 < √((q : ℝ) ^ 2 + 4) := by linarith [egynel hq']
  have hs : √((q : ℝ) ^ 2 + 4) ^ 2 = (q : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  simp only [A, B]
  push_cast
  generalize √((q : ℝ) ^ 2 + 4) = s at *
  have hn : s / 2 + 1 ≠ 0 := by linarith
  have hQ : (q : ℝ) ^ 2 = (s - 2) * (s + 2) := by linarith
  have k : (s/2 - 1)^4 * (3*(s/2)+1) / (2*(s/2+1)^5) = (s-2)^9*(3*s+2) / (2 * (q : ℝ)^10) := by
    rw [show (q : ℝ)^10 = ((s-2)*(s+2))^5 by rw [← hQ]; ring]
    have a : s - 2 ≠ 0 := by linarith
    have b : s + 2 ≠ 0 := by linarith
    rw [show s/2 + 1 = (s+2)/2 by ring, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [k]
  have hq0 : (q : ℝ) ≠ 0 := hq'.ne'
  field_simp
  have e : (q : ℝ)^2 = s^2 - 4 := by linarith
  rw [show (q : ℝ)^10 = ((q : ℝ)^2)^5 by ring, e]; ring

/-- **A lényeg:** két ilyen szám soha nem egymás ellentettje. -/
theorem nem_ellentett {q p : ℚ} (hq : 0 < q) (hp : 0 < p) (hi : Irrational √((q : ℝ) ^ 2 + 4)) :
    ce (√((q : ℝ) ^ 2 + 4) / 2) ≠ -ce (√((p : ℝ) ^ 2 + 4) / 2) := by
  rw [alak hq, alak hp]
  have hs : √((q : ℝ) ^ 2 + 4) ^ 2 = (q : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have ht : √((p : ℝ) ^ 2 + 4) ^ 2 = (p : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  generalize √((q : ℝ) ^ 2 + 4) = s at *
  generalize √((p : ℝ) ^ 2 + 4) = t at *
  intro h
  have hc : (A q + A p) * B q ≠ 0 := mul_ne_zero (by linarith [A_neg hq, A_neg hp]) (B_pos hq).ne'
  -- (A q + A p) + B q · s = −B p · t; négyzetre emelve s racionális volna
  have e : (2 * ((A q + A p) * B q) : ℝ) * s
      = (B p : ℝ)^2 * ((p : ℝ)^2 + 4) - ((A q : ℝ) + A p)^2 - (B q : ℝ)^2 * ((q : ℝ)^2 + 4) := by
    have h' : (A q : ℝ) + A p + B q * s = -(B p * t) := by linarith
    have := congrArg (· ^ 2) h'
    rw [← hs, ← ht]; linear_combination this
  apply hi
  refine ⟨((B p)^2 * (p^2 + 4) - (A q + A p)^2 - (B q)^2 * (q^2 + 4)) / (2 * ((A q + A p) * B q)), ?_⟩
  have hc' : (2 * (((A q : ℝ) + A p) * B q)) ≠ 0 := by
    have : (((A q + A p) * B q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hc
    push_cast at this; exact mul_ne_zero two_ne_zero this
  push_cast
  rw [div_eq_iff hc', ← e]; ring

/-- Racionális szabályra is igaz, ha legalább az egyiknél √(q²+4) irracionális. -/
theorem otodik_rac {q p : ℚ} (hq : 0 < q) (hp : 0 < p) (hi : Irrational √((q : ℝ) ^ 2 + 4))
    (h : psi (√((q : ℝ) ^ 2 + 4) / 2) = psi (√((p : ℝ) ^ 2 + 4) / 2)) : q = p := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rcases (psi_iff (egynel hq') (egynel hp')).mp h with k | k
  · have e := ce_inj (egynel hq') (egynel hp') k
    have e2 : √((q : ℝ) ^ 2 + 4) ^ 2 = √((p : ℝ) ^ 2 + 4) ^ 2 := by rw [show √((q : ℝ) ^ 2 + 4) = √((p : ℝ) ^ 2 + 4) by linarith]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at e2
    have : (q : ℝ) = p := by
      apply (pow_left_inj₀ hq'.le hp'.le two_ne_zero).mp; linarith
    exact_mod_cast this
  · exact absurd k (nem_ellentett hq hp hi)

/-- a² + 4 soha nem négyzetszám, ha a ≥ 1. -/
lemma irrac {a : ℕ} (ha : 0 < a) : Irrational √((a : ℝ) ^ 2 + 4) := by
  have : ¬ IsSquare (a ^ 2 + 4) := by
    rintro ⟨m, hm⟩
    have h1 : a < m := by nlinarith
    have h2 : m < a + 2 := by nlinarith
    obtain rfl : m = a + 1 := by omega
    have : 2 * a = 3 := by nlinarith
    omega
  have k := irrational_sqrt_natCast_iff.mpr this
  push_cast at k; exact k

/-- **Dotti tétele:** az egész szabályt a négy megfigyelő forgásszöge egyértelműen megadja. -/
theorem otodik {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    psi (√((a : ℝ) ^ 2 + 4) / 2) = psi (√((b : ℝ) ^ 2 + 4) / 2) ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := otodik_rac (q := a) (p := b) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by simpa using irrac ha) (by simpa using h)
  exact_mod_cast this

/-! ### 4. A megfigyelőkkel kimondva, és a négy korábbi út mellé téve -/

open Visszafejtes Filter Topology in
lemma gam_eq {a : ℕ} (ha : 0 < a) : gam a = √((a : ℝ) ^ 2 + 4) / 2 := by
  have h := mozgas ha
  have p : 0 < gam a := Real.cosh_pos _
  have : √((a : ℝ) ^ 2 + 4) = 2 * gam a := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; nlinarith
  rw [this]; ring

/-- **Megfigyelőkkel:** két négyes, az egyikben az a, a másikban a b szabályhoz tartozó γ. Ha a két kommutátor nyoma
ugyanaz, a szabály is ugyanaz. -/
theorem megfigyelok {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {g : LinearMap.BilinForm ℝ V} {g' : LinearMap.BilinForm ℝ W} (hV : finrank ℝ V = 4) (hW : finrank ℝ W = 4)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u : Fin 4 → V} {w : Fin 4 → W}
    (hu : Negy g (Visszafejtes.gam a) u) (hw : Negy g' (Visszafejtes.gam b) w) :
    LinearMap.trace ℝ V (komm g u) = LinearMap.trace ℝ W (komm g' w) ↔ a = b := by
  have h1 : 1 < Visszafejtes.gam a := by rw [gam_eq ha]; exact egynel (by exact_mod_cast ha)
  have h2 : 1 < Visszafejtes.gam b := by rw [gam_eq hb]; exact egynel (by exact_mod_cast hb)
  rw [kommutator hV h1 hu, kommutator hW h2 hw, ← otodik ha hb, ← gam_eq ha, ← gam_eq hb, psi_iff h1 h2, ← sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> intro h <;> linarith

open Visszafejtes Spektrum Filter Topology in
/-- **Egy szám, öt út vissza hozzá.** -/
theorem ot_ut {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    [a = b,
      ∃ n, p a n = p b n ∧ p a (n + 2) = p b (n + 2),
      ∃ V, Tendsto (szoras a) atTop (𝓝 V) ∧ Tendsto (szoras b) atTop (𝓝 V),
      ∃ C, Utem a C ∧ Utem b C,
      gam a = gam b,
      psi (gam a) = psi (gam b)].TFAE := by
  have h := oda_vissza ha hb
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := h.out 1 5
  tfae_have 1 ↔ 6 := by rw [gam_eq ha, gam_eq hb, otodik ha hb]
  tfae_finish

/-- Ellenpróba: a = 1-re az `alak` visszaadja az arany értéket. -/
example : A 1 = -1033929 / 2 ∧ B 1 = 231194 := by norm_num [A, B]

end OtodikUt

#print axioms OtodikUt.kis_szog
#print axioms OtodikUt.kettos
#print axioms OtodikUt.alak
#print axioms OtodikUt.nem_ellentett
#print axioms OtodikUt.otodik_rac
#print axioms OtodikUt.otodik
#print axioms OtodikUt.megfigyelok
#print axioms OtodikUt.ot_ut
