import Mathlib

/-!
# Négy megfigyelő: a forgások sorrendje számít, és pontosan ennyit

Négy megfigyelő (egységnyi, időszerű vektor), bármely kettő között ugyanaz a γ. Egy háromszögön körbemenve a tiszta
boostok nem záródnak: Ω szögű forgás marad. Két szomszédos háromszög forgása nem cserélhető fel; a kommutátoruk ψ
szögű forgás. Itt: a pontos képlet, bármilyen ilyen elrendezésre, 4 dimenziós térben.

  Ω = π - 3·arccos(γ/(γ+1)),  cos δ = γ/(2γ+1),  c = 1 - 2·sin⁴(Ω/2)·sin²δ,
  nyom = 4c², vagyis cos ψ = 2c² - 1, ψ = 2·arccos|c|.

A bizonyítás a megfigyelők saját bázisában számol: ott minden boost mátrixa csak γ-tól függ.

A kérdés: ChatGPT (6-os modell, OpenAI), Molnár Gábor kérésére felírva (2026-12-28). A képlet és a gépi bizonyítás:
Opus (Claude, Anthropic). A három megfigyelő forgása (Thomas–Wigner-forgás) ismert.
-/

namespace NegyMegfigyelo

open Module Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V)

/-- A tiszta boost, amely u-t v-be viszi. -/
noncomputable def boost (u v : V) : End ℝ V :=
  1 - (1 + g u v)⁻¹ • (g u + g v).smulRight (u + v) + (2 : ℝ) • (g u).smulRight v

lemma boost_apply (u v x : V) :
    boost g u v x = x - ((1 + g u v)⁻¹ * (g u x + g v x)) • (u + v) + (2 * g u x) • v := by
  simp [boost, smul_smul]

variable {g}

/-- u képe v. -/
theorem boost_visz {u v : V} (hu : g u u = 1) (hs : g v u = g u v) (h : 1 + g u v ≠ 0) :
    boost g u v u = v := by
  rw [boost_apply, hu, hs, inv_mul_cancel₀ h]; module

/-- Ami u-ra és v-re merőleges, a helyén marad: a boost tiszta. -/
theorem boost_meroleges {u v x : V} (h1 : g u x = 0) (h2 : g v x = 0) : boost g u v x = x := by
  rw [boost_apply, h1, h2]; simp

/-- A boost megőrzi a téridő szorzatát. -/
theorem boost_izometria (hsymm : ∀ x y, g x y = g y x) {u v : V} (hu : g u u = 1) (hv : g v v = 1)
    (h : 1 + g u v ≠ 0) (x y : V) : g (boost g u v x) (boost g u v y) = g x y := by
  rw [boost_apply, boost_apply]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hu, hv, hsymm v u, hsymm x u, hsymm x v]
  field_simp
  ring

/-! ### A boost mátrixa a megfigyelők bázisában -/

/-- Páronkénti szorzatok. -/
def gr (γ : ℝ) (i j : Fin 4) : ℝ := if i = j then 1 else γ

noncomputable def P (γ : ℝ) (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r k =>
  (if r = k then 1 else 0) - (1 + γ)⁻¹ * (gr γ i k + gr γ j k) * ((if r = i then 1 else 0) + if r = j then 1 else 0)
    + 2 * gr γ i k * if r = j then 1 else 0

lemma boost_matrix (b : Basis (Fin 4) ℝ V) {γ : ℝ} (hb : ∀ i j, g (b i) (b j) = gr γ i j) {i j : Fin 4} (hij : i ≠ j) :
    LinearMap.toMatrix b b (boost g (b i) (b j)) = P γ i j := by
  ext r k
  rw [LinearMap.toMatrix_apply, boost_apply, hb, hb, hb]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, _root_.smul_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, P, Matrix.of_apply]
  rw [show gr γ i j = γ by simp [gr, hij]]

/-- Körbejárás a háromszögön: i → j → k → i. -/
noncomputable def kor (g : LinearMap.BilinForm ℝ V) (u : Fin 4 → V) (i j k : Fin 4) : End ℝ V :=
  boost g (u k) (u i) * boost g (u j) (u k) * boost g (u i) (u j)

/-- A két szomszédos háromszög (0,1,2) és (0,2,3) forgásának kommutátora. -/
noncomputable def komm (g : LinearMap.BilinForm ℝ V) (u : Fin 4 → V) : End ℝ V :=
  kor g u 0 1 2 * kor g u 0 2 3 * (kor g u 0 2 1 * kor g u 0 3 2)

noncomputable def MA (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 2*γ^2*(γ-1)/(γ+1)^2, 2*γ*(γ-1)*(γ^2-2*γ-1)/(γ+1)^3, 2*γ^2*(γ-1)^2/(γ+1)^3;
     0, 2*γ/(γ+1), (γ-1)*(3*γ+1)/(γ+1)^2, 2*γ*(γ-1)/(γ+1)^2;
     0, -(γ-1)*(3*γ+1)/(γ+1)^2, -4*γ*(γ^2-2*γ-1)/(γ+1)^3, -4*γ^2*(γ-1)/(γ+1)^3;
     0, 0, 0, 1]

noncomputable def MA' (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 2*γ*(γ-1)*(γ^2-2*γ-1)/(γ+1)^3, 2*γ^2*(γ-1)/(γ+1)^2, 2*γ^2*(γ-1)^2/(γ+1)^3;
     0, -4*γ*(γ^2-2*γ-1)/(γ+1)^3, -(γ-1)*(3*γ+1)/(γ+1)^2, -4*γ^2*(γ-1)/(γ+1)^3;
     0, (γ-1)*(3*γ+1)/(γ+1)^2, 2*γ/(γ+1), 2*γ*(γ-1)/(γ+1)^2;
     0, 0, 0, 1]

noncomputable def MB (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 2*γ^2*(γ-1)^2/(γ+1)^3, 2*γ^2*(γ-1)/(γ+1)^2, 2*γ*(γ-1)*(γ^2-2*γ-1)/(γ+1)^3;
     0, 1, 0, 0;
     0, 2*γ*(γ-1)/(γ+1)^2, 2*γ/(γ+1), (γ-1)*(3*γ+1)/(γ+1)^2;
     0, -4*γ^2*(γ-1)/(γ+1)^3, -(γ-1)*(3*γ+1)/(γ+1)^2, -4*γ*(γ^2-2*γ-1)/(γ+1)^3]

noncomputable def MB' (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 2*γ^2*(γ-1)^2/(γ+1)^3, 2*γ*(γ-1)*(γ^2-2*γ-1)/(γ+1)^3, 2*γ^2*(γ-1)/(γ+1)^2;
     0, 1, 0, 0;
     0, -4*γ^2*(γ-1)/(γ+1)^3, -4*γ*(γ^2-2*γ-1)/(γ+1)^3, -(γ-1)*(3*γ+1)/(γ+1)^2;
     0, 2*γ*(γ-1)/(γ+1)^2, (γ-1)*(3*γ+1)/(γ+1)^2, 2*γ/(γ+1)]

section
variable {γ : ℝ} (h : γ + 1 ≠ 0)
include h

lemma szorzatA : P γ 2 0 * P γ 1 2 * P γ 0 1 = MA γ := by
  have h' : 1 + γ ≠ 0 := by rwa [add_comm]
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [P, gr, MA, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

lemma szorzatA' : P γ 1 0 * P γ 2 1 * P γ 0 2 = MA' γ := by
  have h' : 1 + γ ≠ 0 := by rwa [add_comm]
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [P, gr, MA', Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

lemma szorzatB : P γ 3 0 * P γ 2 3 * P γ 0 2 = MB γ := by
  have h' : 1 + γ ≠ 0 := by rwa [add_comm]
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [P, gr, MB, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

lemma szorzatB' : P γ 2 0 * P γ 3 2 * P γ 0 3 = MB' γ := by
  have h' : 1 + γ ≠ 0 := by rwa [add_comm]
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [P, gr, MB', Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- c racionális alakja. -/
lemma nyom_matrix : (MA γ * MB γ * (MA' γ * MB' γ)).trace = 4 * (1 - (γ-1)^4*(3*γ+1)/(2*(γ+1)^5)) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four, MA, MB, MA', MB', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
  field_simp
  ring

end

/-! ### Négy megfigyelő a négydimenziós térben -/

/-- Négy megfigyelő: egységnyiek, és bármely kettő szorzata γ. -/
def Negy (g : LinearMap.BilinForm ℝ V) (γ : ℝ) (u : Fin 4 → V) : Prop := ∀ i j, g (u i) (u j) = gr γ i j

lemma gr_osszeg (γ : ℝ) (c : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i, c i * gr γ i j = (1 - γ) * c j + γ * ∑ i, c i := by
  fin_cases j <;> simp [gr, Fin.sum_univ_four] <;> ring

/-- Ha γ > 1, a négy megfigyelő független: együtt az egész téridőt kifeszítik. -/
lemma fuggetlen {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) : LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e : ∀ j, (1 - γ) * c j + γ * ∑ i, c i = 0 := by
    intro j
    rw [← gr_osszeg]
    have := congrArg (fun x => g x (u j)) hc
    simpa [LinearMap.sum_apply, hu _ j] using this
  have s : ∑ i, c i = 0 := by
    have a := e 0; have b := e 1; have d := e 2; have f := e 3
    rw [Fin.sum_univ_four] at *
    have : (1 + 3 * γ) * (c 0 + c 1 + c 2 + c 3) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  intro j
  have := e j
  rw [s, mul_zero, add_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (by linarith)

/-- A négy megfigyelő mint bázis. -/
noncomputable def bazis (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) :
    Basis (Fin 4) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank (fuggetlen hγ hu) (by simp [h4])

lemma bazis_apply (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) (i : Fin 4) :
    bazis h4 hγ hu i = u i := by simp [bazis]

section
variable (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u)
include h4 hγ hu

lemma kor_matrix {i j k : Fin 4} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ i) :
    LinearMap.toMatrix (bazis h4 hγ hu) (bazis h4 hγ hu) (kor g u i j k) = P γ k i * P γ j k * P γ i j := by
  have hb : ∀ i j, g (bazis h4 hγ hu i) (bazis h4 hγ hu j) = gr γ i j := fun i j => by
    rw [bazis_apply, bazis_apply, hu]
  have e : ∀ i, u i = bazis h4 hγ hu i := fun i => (bazis_apply h4 hγ hu i).symm
  unfold kor
  rw [e i, e j, e k, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, boost_matrix _ hb h1, boost_matrix _ hb h2,
    boost_matrix _ hb h3]

/-- A visszafelé vett kör az eredeti inverze. -/
theorem kor_inverz : kor g u 0 1 2 * kor g u 0 2 1 = 1 ∧ kor g u 0 2 3 * kor g u 0 3 2 = 1 := by
  have h : γ + 1 ≠ 0 := by linarith
  constructor
  · apply (LinearMap.toMatrix (bazis h4 hγ hu) (bazis h4 hγ hu)).injective
    rw [LinearMap.toMatrix_mul, kor_matrix h4 hγ hu (by decide) (by decide) (by decide),
      kor_matrix h4 hγ hu (by decide) (by decide) (by decide), szorzatA h, szorzatA' h, LinearMap.toMatrix_one]
    ext r k
    fin_cases r <;> fin_cases k <;> simp [MA, MA', Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring
  · apply (LinearMap.toMatrix (bazis h4 hγ hu) (bazis h4 hγ hu)).injective
    rw [LinearMap.toMatrix_mul, kor_matrix h4 hγ hu (by decide) (by decide) (by decide),
      kor_matrix h4 hγ hu (by decide) (by decide) (by decide), szorzatB h, szorzatB' h, LinearMap.toMatrix_one]
    ext r k
    fin_cases r <;> fin_cases k <;> simp [MB, MB', Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Egy háromszög forgásának nyoma: 2 + 2(3x - 4x³), x = γ/(γ+1). -/
theorem kor_nyom : LinearMap.trace ℝ V (kor g u 0 1 2) = 2 + 2 * (3 * (γ / (γ + 1)) - 4 * (γ / (γ + 1)) ^ 3) ∧
    LinearMap.trace ℝ V (kor g u 0 2 3) = 2 + 2 * (3 * (γ / (γ + 1)) - 4 * (γ / (γ + 1)) ^ 3) := by
  have h : γ + 1 ≠ 0 := by linarith
  constructor
  · rw [LinearMap.trace_eq_matrix_trace ℝ (bazis h4 hγ hu), kor_matrix h4 hγ hu (by decide) (by decide) (by decide),
      szorzatA h]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, MA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
    field_simp; ring
  · rw [LinearMap.trace_eq_matrix_trace ℝ (bazis h4 hγ hu), kor_matrix h4 hγ hu (by decide) (by decide) (by decide),
      szorzatB h]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, MB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
    field_simp; ring

/-- A kommutátor nyoma, racionális alakban. -/
theorem komm_nyom :
    LinearMap.trace ℝ V (komm g u) = 4 * (1 - (γ-1)^4*(3*γ+1)/(2*(γ+1)^5)) ^ 2 := by
  have h : γ + 1 ≠ 0 := by linarith
  rw [LinearMap.trace_eq_matrix_trace ℝ (bazis h4 hγ hu), komm, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, kor_matrix h4 hγ hu (by decide) (by decide) (by decide),
    kor_matrix h4 hγ hu (by decide) (by decide) (by decide), kor_matrix h4 hγ hu (by decide) (by decide) (by decide),
    kor_matrix h4 hγ hu (by decide) (by decide) (by decide), szorzatA h, szorzatB h, szorzatA' h, szorzatB' h,
    nyom_matrix h]

/-- A két forgás és a kommutátor is helyben hagyja a 0. megfigyelőt: valódi forgások az ő terében. -/
theorem marad : kor g u 0 1 2 (u 0) = u 0 ∧ kor g u 0 2 3 (u 0) = u 0 ∧ komm g u (u 0) = u 0 := by
  have o : ∀ {i j}, i ≠ j → boost g (u i) (u j) (u i) = u j := fun {i j} hij =>
    boost_visz (by rw [hu]; simp [gr]) (by rw [hu, hu]; simp [gr, eq_comm])
      (by rw [hu]; simp only [gr, hij, ite_false]; linarith)
  have k : ∀ {i j}, (0 : Fin 4) ≠ i → i ≠ j → j ≠ 0 → kor g u 0 i j (u 0) = u 0 := fun {i j} a b c => by
    simp only [kor, mul_apply_eq_comp]; rw [o a, o b, o c]
  refine ⟨k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide), ?_⟩
  simp only [komm, mul_apply_eq_comp]
  rw [k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide),
    k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide)]

end

/-! ### Szögekkel -/

/-- Egy háromszög forgásszöge. -/
noncomputable def Om (γ : ℝ) : ℝ := Real.pi - 3 * Real.arccos (γ / (γ + 1))
/-- A két forgástengely szöge. -/
noncomputable def del (γ : ℝ) : ℝ := Real.arccos (γ / (2 * γ + 1))
/-- cos(ψ/2), előjellel. -/
noncomputable def ce (γ : ℝ) : ℝ := 1 - 2 * Real.sin (Om γ / 2) ^ 4 * Real.sin (del γ) ^ 2

lemma cos_Om {γ : ℝ} (hγ : 1 < γ) : Real.cos (Om γ) = 3 * (γ / (γ + 1)) - 4 * (γ / (γ + 1)) ^ 3 := by
  have h0 : 0 < γ + 1 := by linarith
  have h1 : γ / (γ + 1) ≤ 1 := by rw [div_le_one h0]; linarith
  have h2 : 0 ≤ γ / (γ + 1) := by positivity
  rw [Om, Real.cos_pi_sub, Real.cos_three_mul, Real.cos_arccos (by linarith) h1]; ring

lemma ce_eq {γ : ℝ} (hγ : 1 < γ) : ce γ = 1 - (γ-1)^4*(3*γ+1)/(2*(γ+1)^5) := by
  have h0 : 0 < 2 * γ + 1 := by linarith
  have h1 : γ / (2 * γ + 1) ≤ 1 := by rw [div_le_one h0]; linarith
  have h2 : 0 ≤ γ / (2 * γ + 1) := by positivity
  have s1 : Real.sin (Om γ / 2) ^ 2 = (1 - Real.cos (Om γ)) / 2 := by
    rw [Real.sin_sq_eq_half_sub]; ring_nf
  have s2 : Real.sin (del γ) ^ 2 = 1 - (γ / (2 * γ + 1)) ^ 2 := by
    rw [Real.sin_sq, del, Real.cos_arccos (by linarith) h1]
  have h3 : γ + 1 ≠ 0 := by linarith
  rw [ce, show Real.sin (Om γ / 2) ^ 4 = (Real.sin (Om γ / 2) ^ 2) ^ 2 by ring, s1, s2, cos_Om hγ]
  field_simp; ring

/-- **Egy háromszög:** a forgás nyoma 2 + 2·cos Ω. -/
theorem haromszog (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) :
    LinearMap.trace ℝ V (kor g u 0 1 2) = 2 + 2 * Real.cos (Om γ) ∧
      LinearMap.trace ℝ V (kor g u 0 2 3) = 2 + 2 * Real.cos (Om γ) := by
  rw [cos_Om hγ]; exact kor_nyom h4 hγ hu

/-- **A tengelyek szöge:** a két forgás tengelye (a háromszög síkjára és a 0. megfigyelőre merőleges irány)
δ szöget zár be, cos²δ = (γ/(2γ+1))². -/
theorem tengely (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) {n m : V}
    (hn : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), g (u i) n = 0) (hm : ∀ i ∈ ({0, 2, 3} : Finset (Fin 4)), g (u i) m = 0) :
    kor g u 0 1 2 n = n ∧ kor g u 0 2 3 m = m ∧
      g n m ^ 2 = Real.cos (del γ) ^ 2 * (g n n * g m m) := by
  have h0 : 0 < 2 * γ + 1 := by linarith
  have h1 : γ / (2 * γ + 1) ≤ 1 := by rw [div_le_one h0]; linarith
  have h2 : 0 ≤ γ / (2 * γ + 1) := by positivity
  have n0 := hn 0 (by decide); have n1 := hn 1 (by decide); have n2 := hn 2 (by decide)
  have m0 := hm 0 (by decide); have m2 := hm 2 (by decide); have m3 := hm 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp only [kor, mul_apply_eq_comp]
    rw [boost_meroleges n0 n1, boost_meroleges n1 n2, boost_meroleges n2 n0]
  · simp only [kor, mul_apply_eq_comp]
    rw [boost_meroleges m0 m2, boost_meroleges m2 m3, boost_meroleges m3 m0]
  · rw [del, Real.cos_arccos (by linarith) h1]
    have ki : ∀ x : V, ∃ c : Fin 4 → ℝ, x = ∑ i, c i • u i := fun x =>
      ⟨fun i => (bazis h4 hγ hu).repr x i, by
        conv_lhs => rw [← (bazis h4 hγ hu).sum_repr x]
        simp [bazis_apply]⟩
    obtain ⟨c, rfl⟩ := ki n
    obtain ⟨d, rfl⟩ := ki m
    simp only [Fin.sum_univ_four, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu _ _, gr]
      at n0 n1 n2 m0 m2 m3 ⊢
    norm_num [Fin.ext_iff] at n0 n1 n2 m0 m2 m3 ⊢
    have g1 : 1 - γ ≠ 0 := by linarith
    have c1 : c 1 = c 0 := by apply mul_left_cancel₀ g1; linarith
    have c2 : c 2 = c 0 := by apply mul_left_cancel₀ g1; linarith
    have d2 : d 2 = d 0 := by apply mul_left_cancel₀ g1; linarith
    have d3 : d 3 = d 0 := by apply mul_left_cancel₀ g1; linarith
    have hg : γ ≠ 0 := by linarith
    have c3 : c 3 = -(1 + 2 * γ) / γ * c 0 := by
      rw [c1, c2] at n0; field_simp; linarith
    have d1 : d 1 = -(1 + 2 * γ) / γ * d 0 := by
      rw [d2, d3] at m0; field_simp; linarith
    rw [c1, c2, c3, d1, d2, d3]
    field_simp; ring

/-- **Főtétel.** Bármely négy megfigyelőre, akik között páronként ugyanaz a γ > 1 áll: a két szomszédos háromszög
forgásának kommutátora olyan ψ szögű forgás, amelyre 2 + 2·cos ψ = 4c², c = 1 - 2·sin⁴(Ω/2)·sin²δ. -/
theorem kommutator (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) :
    LinearMap.trace ℝ V (komm g u) = 4 * ce γ ^ 2 := by
  rw [ce_eq hγ, komm_nyom h4 hγ hu]

/-- A kommutátor szöge, 0 és π között. -/
noncomputable def psi (γ : ℝ) : ℝ := 2 * Real.arccos |ce γ|

lemma ce_abs {γ : ℝ} (hγ : 1 < γ) : |ce γ| < 1 := by
  have e := ce_eq hγ
  have h0 : 0 < γ - 1 := by linarith
  have h1 : 0 < γ + 1 := by linarith
  have a : 0 < (γ-1)^4*(3*γ+1)/(2*(γ+1)^5) := by
    have : 0 < 3 * γ + 1 := by linarith
    positivity
  have b : (γ-1)^4*(3*γ+1)/(2*(γ+1)^5) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have p : (γ-1)^4 ≤ (γ+1)^4 := by gcongr; linarith
    nlinarith [pow_pos h1 4, pow_pos h1 5]
  rw [e, abs_lt]; constructor <;> linarith

/-- **A nyom szöggel:** 2 + 2·cos ψ. -/
theorem kommutator_szog (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) :
    LinearMap.trace ℝ V (komm g u) = 2 + 2 * Real.cos (psi γ) := by
  rw [kommutator h4 hγ hu, psi, Real.cos_two_mul, Real.cos_arccos (by linarith [abs_nonneg (ce γ)]) (ce_abs hγ).le, sq_abs]
  ring

/-- **A sorrend mindig számít:** ha a megfigyelők mozognak egymáshoz képest (γ > 1), a két forgás nem cserélhető fel. -/
theorem nem_cserelheto (h4 : finrank ℝ V = 4) {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → V} (hu : Negy g γ u) :
    kor g u 0 1 2 * kor g u 0 2 3 ≠ kor g u 0 2 3 * kor g u 0 1 2 := by
  intro e
  obtain ⟨a, b⟩ := kor_inverz h4 hγ hu
  have : komm g u = 1 := by
    have a' : kor g u 0 1 2 * kor g u 0 2 1 = 1 := a
    rw [komm, e, mul_assoc, ← mul_assoc (kor g u 0 1 2), a', one_mul, b]
  have t := kommutator h4 hγ hu
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  rw [‹komm g u = 1›, Module.End.one_eq_id, LinearMap.trace_id, h4] at t
  have := ce_abs hγ
  have : ce γ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr this
  push_cast at t; linarith

/-- **Az aranylépésnél** (a = 1, γ = √5/2) a c pontos értéke 231194·√5 - 1033929/2 (ψ ≈ 0,5103°). -/
theorem arany : ce (√5 / 2) = 231194 * √5 - 1033929 / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [ce_eq (by linarith)]
  have h : (√5 + 2) ≠ 0 := by linarith
  have i : (√5 / 2 + 1)⁻¹ = 2 * (√5 - 2) := by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, eq_comm]
    field_simp; nlinarith
  rw [show (√5/2-1)^4*(3*(√5/2)+1)/(2*(√5/2+1)^5) = (√5/2-1)^4*(3*(√5/2)+1)/2*((√5/2+1)⁻¹)^5 by field_simp, i]
  generalize √5 = s at *
  linear_combination (-3*s^8/2 + 26*s^7 - 411*s^6/2 + 994*s^5 - 6759*s^4/2 + 9002*s^3 - 41859*s^2/2 + 46546*s - 206991/2) * h5

/-- **A szög nem nő végig:** 21 és 22 között van olyan γ, ahol ψ pontosan 180°. -/
theorem felfordulat : ∃ γ, 21 < γ ∧ γ < 22 ∧ psi γ = Real.pi := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun γ => 2*(γ+1)^5 - (γ-1)^4*(3*γ+1) := ⟨_, rfl⟩
  have c : Continuous f := by rw [hf]; fun_prop
  have p1 : 0 < f 21 := by rw [hf]; norm_num
  have p2 : f 22 < 0 := by rw [hf]; norm_num
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' (by norm_num : (21 : ℝ) ≤ 22) c.continuousOn ⟨p2, p1⟩
  rw [hf] at h3
  refine ⟨γ, h1, h2, ?_⟩
  have h0 : 0 < γ + 1 := by linarith
  have : ce γ = 0 := by
    rw [ce_eq (by linarith), sub_eq_zero, eq_comm, div_eq_one_iff_eq (by positivity)]
    simp only at h3; linarith
  rw [psi, this]; simp; ring

/-! ### Ilyen négyes van -/

/-- A téridő szorzata a megszokott koordinátákban. -/
noncomputable def eta : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal ![1, -1, -1, -1])

/-- Szabályos tetraéder: minden γ ≥ 1-re van négy ilyen megfigyelő. -/
theorem van {γ : ℝ} (hγ : 1 ≤ γ) : ∃ u : Fin 4 → (Fin 4 → ℝ), Negy eta γ u := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = (γ - 1) / 4 := ⟨√((γ - 1) / 4), Real.sq_sqrt (by linarith)⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G ^ 2 = 1 + 3 * s ^ 2 := ⟨√(1 + 3 * s ^ 2), Real.sq_sqrt (by positivity)⟩
  refine ⟨![![G, s, s, s], ![G, s, -s, -s], ![G, -s, s, -s], ![G, -s, -s, s]], fun i j => ?_⟩
  have : γ = 1 + 4 * s ^ 2 := by rw [hs]; ring
  rw [eta, Matrix.toBilin'_apply, this]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, Matrix.diagonal, gr] <;> nlinarith

end NegyMegfigyelo

#print axioms NegyMegfigyelo.boost_visz
#print axioms NegyMegfigyelo.boost_meroleges
#print axioms NegyMegfigyelo.boost_izometria
#print axioms NegyMegfigyelo.kor_inverz
#print axioms NegyMegfigyelo.marad
#print axioms NegyMegfigyelo.haromszog
#print axioms NegyMegfigyelo.tengely
#print axioms NegyMegfigyelo.kommutator
#print axioms NegyMegfigyelo.kommutator_szog
#print axioms NegyMegfigyelo.nem_cserelheto
#print axioms NegyMegfigyelo.arany
#print axioms NegyMegfigyelo.felfordulat
#print axioms NegyMegfigyelo.van
