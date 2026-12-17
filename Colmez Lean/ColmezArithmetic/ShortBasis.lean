/-
Adapted from Axiom Math, erh-totally-real, revision
c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE}.
Source: lean/New/UpperBound/Size/ShortColumns.lean, lines 274–559.
Changes: restricted imports, local namespace and corrected documentation
for the short basis constant. Added the equal-rank case of
JetConjugatesAndBounds.lean, lines 546–560, in this namespace.
The construction and bounds are unchanged.
-/
import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.GLn.Dual

noncomputable section
open New
namespace Colmez.Short

open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

theorem sum_diagramWeight_eq_boxes {n I : Type} [Fintype n] [DecidableEq n]
    [Fintype I] {κ : I → ℕ → ℕ} :
    ∑ x : I × Fin (Fintype.card n), diagramWeight (rankAt fun _ : I ↦ n) κ (x.1, x.2) =
      boxes κ (Fintype.card n) := by
  simp only [sum_prod_type, diagramWeight_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  calc ∑ i : Fin (card n), ∑ k ∈ Ioo (i : ℕ) (card n), κ τ k
    _ = ∑ k ∈ range (card n), ∑ _i ∈ {i : Fin (card n) | i < k}, κ τ k := sum_comm' (by grind)
    _ = ∑ k ∈ range (card n), k * κ τ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        simp [Fin.card_filter_val_lt, (mem_range.mp hk).le]

/-! ### Short forms -/

/-- A form φ is B-short if each value φ(g) is integral for Weyl's lattice at g at every p-adic
embedding, and all conjugates of φ(g) under Aut(ℂ) have squared norm at most B. -/
def IsShort (B : ℝ) (φ : AlgForm n κ e) : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], GaugeLe 1 1 φ) ∧
  ∀ (σ : ℂ ≃+* ℂ) (g : Gf E n), weylNormSq (σ ∘ φ.val g) ≤ B

/-- Let G_f = `Gf E n` be the unitary group of the form ∑ xᵢx̄ᵢ over the finite adeles of the CM
field E, and φ an algebraic form on G_f of weight (κ, e): at the infinite place τ the Young diagram
has κ τ h columns of height h, and e τ is the power of the determinant. Let φ be B-short, and let
k ∈ G_f have integral entries (`New.stdLevel`). Then φ minus its right translate by k is
4B-short. -/
lemma IsShort.sub_translate {B : ℝ} {k : Gf E n} {φ : AlgForm n κ e} (hφ : IsShort B φ)
    (hk : k ∈ stdLevel E n) :
    IsShort (4 * B) (φ - algFormRep κ e k φ) := by
  obtain ⟨h_int, h_norm⟩ := hφ
  refine ⟨fun p _ _ ↦ ?_, fun σ g ↦ ?_⟩
  · -- The integral forms are a module, and the gauge is unchanged under g ↦ g * k.
    have translate_int : GaugeLe 1 1 (algFormRep κ e k φ) :=
      fun g ↦ by simpa [weylGauge_mul_of_mem_integralAbove, stdLevel_le_localLevel hk] using h_int p
                   (g * k)
    have h_sub : φ - algFormRep κ e k φ ∈ integralFormsAt (p := p) ⊤ 1 :=
      sub_mem (Submodule.mem_inf.2 ⟨mem_top, h_int p⟩)
        (Submodule.mem_inf.2 ⟨mem_top, translate_int⟩)
    exact (Submodule.mem_inf.1 h_sub).2
  · -- Parallelogram law: `‖a - b‖² = 2 ‖a‖² + 2 ‖b‖² - ‖a + b‖² ≤ 4 B`.
    have parallelogram :
        weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) + weylNormSq (σ ∘ (φ.val g + φ.val (g * k))) =
          2 * weylNormSq (σ ∘ φ.val g) + 2 * weylNormSq (σ ∘ φ.val (g * k)) := by
      simp [weylNormSq, mulVec_sub, mulVec_add]
      ring
    change weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) ≤ 4 * B
    linarith [h_norm σ g, h_norm σ (g * k), weylNormSq_nonneg (σ ∘ (φ.val g + φ.val (g * k)))]

/-- Let y be an array over ℂ_p with entries of absolute value at most 1. The evaluation vector
`New.weylEval` at y has norm at most 1: its coordinates are the values at y of the products of
minors `New.nablaBasis`, which are polynomials with integer coefficients. -/
lemma norm_weylEval_le_one_of_integral {p : ℕ} [Fact p.Prime]
    {y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ_[p]}
    (hy : ∀ x : (Σ _ : InfinitePlace E, n) × ℕ, ‖y x‖ ≤ 1) :
    ‖weylEval (fun _ : InfinitePlace E ↦ n) κ y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  rw [weylEval, ← map_nablaBasis (Int.castRingHom ℂ_[p]), eval_map]
  change eval₂ (Int.castRingHom ℂ_[p]) y (nablaBasis ℤ (fun _ ↦ n) κ i) ∈
    NormedField.valuation.integer
  exact eval₂_mem (by simp) hy

/-- The product of the actions of `G` in weight (κ, e) and of `Z` in weight (κ, 0) is the product
of the powers `(det G_τ) ^ e_τ` times the Schur matrix of `G Z`. The Schur matrix `schur κ z` is the
map that a family `z` of matrices induces on the Weyl module of the diagram with `κ τ h` columns
of height `h` at `τ`. -/
lemma weylRep_mul_weylRep_zero {R : Type} [CommRing R] (G Z : InfinitePlace E → GL n R) :
    weylRep κ e G * weylRep κ 0 Z =
      (∏ τ : InfinitePlace E, (G τ).det ^ e τ) •
        schur κ (fun τ : InfinitePlace E ↦ (G τ).val * (Z τ).val) := by
  simp [weylRep]

/-- Let g lie in G_f = `Gf E n`, the unitary group of rank n over the finite adeles of the CM field
E. A family h of invertible matrices h_τ, indexed by the infinite places τ, acts in weight (κ, e)
(`New.weylRep`) by ∏_τ det(h_τ)^(e_τ) times its action on the Weyl module whose Young diagram at τ
has κ τ h columns of height h.

Let Y₀ and Y_τ be invertible matrices over E such that g⁻¹Y₀ and each g^(−e_τ)Y_τ are integral
(entries in Ô), and let the entries of y be integral elements of ℂ_p. Act on the evaluation vector
at y by Y₀ in weight (κ, 0), multiply by ∏_τ det Y_τ, and act by g⁻¹ in weight (κ, e): the result
has coordinates of absolute value at most 1. Here E goes to ℂ_p by `New.weightEmbedding` at τ, for
the chosen embedding ιₚ of ℂ, and its finite adeles by the extension `New.adeleExtension` of that
map. -/
lemma norm_weylRep_mulVec_det_smul_weylEval_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {g : Gf E n} {Y₀ : GL n E} {Y : InfinitePlace E → GL n E}
    (hY₀ : IsIntMatrix (Ô E) (g⁻¹.val.val * Y₀.val.map (algebraMap E (𝔸f E))))
    (hY : ∀ τ : InfinitePlace E,
      IsIntMatrix (Ô E) ((g ^ e τ)⁻¹.val.val * (Y τ).val.map (algebraMap E (𝔸f E))))
    {y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ_[p]}
    (hy : ∀ x : ((_ : InfinitePlace E) × n) × ℕ, ‖y x‖ ≤ 1) :
    ‖weylRep κ e
        (fun τ : InfinitePlace E ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val) *ᵥ
      ((∏ τ : InfinitePlace E, ((Y τ).map (weightEmbedding ιₚ τ)).det) •
          weylRep κ 0 fun τ : InfinitePlace E ↦ Y₀.map (weightEmbedding ιₚ τ)) *ᵥ
        weylEval (fun _ : InfinitePlace E ↦ n) κ y‖ ≤ 1 := by
  -- The vector is a product of determinants of integral matrices times the Schur matrix of
  -- integral matrices applied to the values at `y` of polynomials with integer coefficients.
  set gInv : InfinitePlace E → GL n ℂ_[p] :=
    fun τ ↦ GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val
  set Y₀p : InfinitePlace E → GL n ℂ_[p] := fun τ ↦ Y₀.map (weightEmbedding ιₚ τ)
  let d (τ : InfinitePlace E) : ℂ_[p]ˣ :=
    ((Y τ).map (weightEmbedding ιₚ τ)).det * (gInv τ).det ^ e τ
  have h_det (τ : InfinitePlace E) : ‖(d τ).val‖ ≤ 1 := by
    have gInv_pow : gInv τ ^ e τ =
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g ^ e τ)⁻¹.val := by
      rw [← map_zpow, ← SubgroupClass.coe_zpow, _root_.inv_zpow]
    have det_gInv_pow : ((gInv τ).det ^ e τ).val =
        adeleExtension (weightEmbedding ιₚ τ) (g ^ e τ)⁻¹.val.val.det := by
      rw [← map_zpow, gInv_pow, RingHom.map_det]
      rfl
    have det_Y : ((Y τ).map (weightEmbedding ιₚ τ)).det.val =
        adeleExtension (weightEmbedding ιₚ τ) ((Y τ).val.map (algebraMap E (𝔸f E))).det := by
      simp [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [Units.val_mul, det_gInv_pow, det_Y, ← map_mul, mul_comm, ← det_mul]
    exact norm_adeleExtension_le_one _ (hY τ).det_mem
  have h_entry (τ : InfinitePlace E) (i j : n) : ‖((gInv τ).val * (Y₀p τ).val) i j‖ ≤ 1 := by
    -- Without `map_inv` the inverse of `g` stays inside the image under the embedding.
    simpa [gInv, Y₀p, Matrix.mul_apply, -map_inv] using
      norm_adeleExtension_le_one (weightEmbedding ιₚ τ) (hY₀ i j)
  have h_prod : ∏ τ, ‖(d τ).val‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun τ _ ↦ norm_nonneg _) fun τ _ ↦ h_det τ
  have h_schur : ‖schur κ (fun τ ↦ (gInv τ).val * (Y₀p τ).val) *ᵥ weylEval _ κ y‖ ≤ 1 :=
    (norm_schur_mulVec_le .refl h_entry _).trans (norm_weylEval_le_one_of_integral hy)
  -- Acting with `g⁻¹` after `Y₀` gives the determinants `d τ` times the Schur matrix of `g⁻¹ Y₀`.
  calc
    _ = ‖(∏ τ, (d τ).val) •
          (schur κ (fun τ ↦ (gInv τ).val * (Y₀p τ).val) *ᵥ weylEval _ κ y)‖ := by
      rw [mulVec_mulVec, Matrix.mul_smul, weylRep_mul_weylRep_zero, smul_smul, ← prod_mul_distrib,
        smul_mulVec, Units.smul_def, Units.coe_prod]
    _ = (∏ τ, ‖(d τ).val‖) *
          ‖schur κ (fun τ ↦ (gInv τ).val * (Y₀p τ).val) *ᵥ weylEval _ κ y‖ := by
      rw [norm_smul, norm_prod]
    _ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) h_prod).trans h_schur

/-- Consider the Weyl module whose Young diagram at the infinite place τ of E has κ τ h columns of
height h. A family Y₀ of invertible matrices indexed by the infinite places acts on it by
`New.weylRep` κ 0 Y₀.

Let R be at least the rank n, let the complex matrices of the families Y₀ and Y have entries of
absolute value at most R, and let y have entries of absolute value at most 1. Let M be at least n·f
plus the number of boxes of κ in columns of height below n (`New.boxes`), where f is the number of
infinite places, and let R^(6M) ≤ B. Then ∏_τ det Y_τ times the image under Y₀ of the evaluation
vector at y has squared norm at most B. -/
lemma weylNormSq_det_smul_weylRep_mulVec_weylEval_le [Nonempty n] {R B : ℝ} {M : ℕ}
    (hn_le : Fintype.card n ≤ R)
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ (Fintype.card n) ≤ M)
    (hB : R ^ (6 * M) ≤ B) {Y₀ Y : InfinitePlace E → GL n ℂ}
    (hY₀ : ∀ (τ : InfinitePlace E) (i j : n), ‖(Y₀ τ).val i j‖ ≤ R)
    (hY : ∀ (τ : InfinitePlace E) (i j : n), ‖(Y τ).val i j‖ ≤ R)
    {y : ((_ : InfinitePlace E) × n) × ℕ → ℂ}
    (hy : ∀ x : ((_ : InfinitePlace E) × n) × ℕ, ‖y x‖ ≤ 1) :
    weylNormSq (((∏ τ : InfinitePlace E, (Y τ).det) • weylRep κ 0 Y₀) *ᵥ
      weylEval (fun _ : InfinitePlace E ↦ n) κ y) ≤ B := by
  -- The evaluation vector at `y` is `schur κ` of the square frame of `y` applied to a unit vector,
  -- so the action of `Y₀` gives `schur κ z` of that unit vector.
  have one_le : 1 ≤ R := (Nat.one_le_cast.2 Fintype.card_pos).trans hn_le
  let z (τ : InfinitePlace E) : Matrix n n ℂ :=
    (Y₀ τ).val * GL.squarePart (GL.rowEquivFin fun _ : InfinitePlace E ↦ n) y τ
  let u : WeylIndex n κ → ℂ := weylEval _ κ (permArray fun τ a ↦ GL.rowEquivFin (fun _ ↦ n) τ a)
  have h_ev : weylRep κ 0 Y₀ *ᵥ weylEval (fun _ : InfinitePlace E ↦ n) κ y = schur κ z *ᵥ u := by
    simp [weylRep, z, u, ← GL.schur_squarePart_mulVec (GL.rowEquivFin _) y]
  -- `schur κ z` multiplies the squared norm by at most `∏ ρ τ i ^ λ(τ, i)`, where `∑ i, ρ τ i` is
  -- at most the sum of the squared entries of `z τ`, each at most `(n R)²`.
  obtain ⟨ρ, hρ, schur_le⟩ := weylNormSq_schur_le (κ := κ) .refl z
  have ρ_le (τ : InfinitePlace E) (i : Fin (card n)) : ρ τ i ≤ R ^ 6 :=
    calc (ρ τ i : ℝ) ≤ ∑ a, ∑ b, ‖z τ a b‖ ^ 2 :=
        (NNReal.coe_mono (single_le_sum_of_canonicallyOrdered (by simp))).trans (hρ τ)
      _ ≤ ∑ _ : n, ∑ _ : n, (∑ _ : n, R * 1) ^ 2 := by
        gcongr
        exact norm_sum_le_of_le _ fun k _ ↦ norm_mul_le_of_le (hY₀ τ _ k) (hy _)
      _ = card n ^ 4 * R ^ 2 := by simp [field]
      _ ≤ R ^ 6 := by grw [hn_le, ← pow_add]
  -- `|det Y| ≤ ‖Y‖ ^ n ≤ (n² R) ^ n ≤ (R ^ 3) ^ n`.
  have det_le (τ : InfinitePlace E) : ‖(Y τ).val.det‖ ^ 2 ≤ (R ^ 6) ^ card n := by
    grw [norm_det_le_norm_pow, l2_opNorm_le_of_apply (hY τ), ← sq, hn_le]
    exact le_of_eq (by ring)
  have h_dets : ‖∏ τ, (Y τ).val.det‖ ^ 2 ≤ (R ^ 6) ^ (card n * card (InfinitePlace E)) := by
    simpa [← pow_mul, ← prod_pow, mul_assoc] using
      prod_le_prod₀ (s := univ) (by simp) fun τ _ ↦ det_le τ
  -- The exponents λ(τ, i) add up to the number of boxes.
  have h_schur : weylNormSq (schur κ z *ᵥ u) ≤ (R ^ 6) ^ boxes κ (card n) := by
    grw [schur_le, GL.weylNormSq_weylEval_permArray]
    rw [← sum_diagramWeight_eq_boxes, ← prod_pow_eq_pow_sum, prod_prod_type, mul_one]
    simp only [NNReal.coe_prod, NNReal.coe_pow, prod_range]
    gcongr
    exact ρ_le _ _
  rw [smul_mulVec, h_ev, Units.smul_def, weylNormSq_smul, Units.coe_prod]
  calc
    _ ≤ (R ^ 6) ^ (card n * card (InfinitePlace E)) * (R ^ 6) ^ boxes κ (card n) :=
      mul_le_mul h_dets h_schur (weylNormSq_nonneg _) (by positivity)
    _ ≤ R ^ (6 * M) := by grw [← pow_add, ← pow_mul, hM]
    _ ≤ B := hB

/-- Let K be a level of the finite adelic unitary group G_f that is free: Γ ∩ gKg⁻¹ is trivial for
every g, where Γ is the group of rational points. Let x be in G_f and let v be a coordinate vector
of weight (κ, e). Suppose that for every prime p and every embedding ι of ℂ in ℂ_p the coordinates
of x⁻¹·ι(v) have absolute value at most 1 (`New.weylGauge`), and that every conjugate of v under
Aut(ℂ) has squared norm at most B (`New.weylNormSq`). Then the delta form at x made from v is
B-short (`Colmez.Short.IsShort`): its values are integral at every p-adic embedding and their conjugates have
squared norm at most B. The delta form is supported on ΓxK, and its value at y is the sum of γ⁻¹·v
over the rational γ with x⁻¹γy ∈ K. -/
lemma isShort_deltaForm {K : Subgroup (Gf E n)} [IsLevel K]
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) {B : ℝ} {x : Gf E n}
    {v : WeylIndex n κ → ℂ}
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], weylGauge (p := p) κ e x v ≤ 1)
    (h_norm : ∀ σ : ℂ ≃+* ℂ, weylNormSq (σ ∘ v) ≤ B) :
    IsShort B (deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) x v).val := by
  set φ : AlgForm n κ e :=
    (deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) x v).val
  have h_order (k : K) : IsOfFinOrder ((1 : K →* ℂ) k) := by simp
  refine ⟨fun p _ _ g ↦ ?_, fun σ g ↦ ?_⟩
  · calc weylGauge κ e (g * 1) (φ.val g) = weylGauge κ e g (φ.val g) := by rw [mul_one]
      _ ≤ weylGauge κ e x v := weylGauge_deltaForm_le h_order
      _ ≤ 1 := h_int p
  · -- At a free level the stabiliser of the coset `x K` is trivial.
    have h_card : Nat.card (classAut stdEmbFin.range K x) = 1 := Subgroup.card_eq_one.2 (free x)
    calc weylNormSq (σ ∘ φ.val g)
        ≤ (Nat.card (classAut stdEmbFin.range K x) : ℝ) ^ 2 * weylNormSq (σ ∘ v) :=
          weylNormSq_deltaForm_le h_order σ x v g
      _ = weylNormSq (σ ∘ v) := by rw [h_card, Nat.cast_one, one_pow, one_mul]
      _ ≤ B := h_norm σ

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Consider algebraic forms on the finite adelic unitary group G_f of rank n over E, of weight (κ,
e): at the infinite place τ the Young diagram has κ τ h columns of height h, and e τ is the power of
the determinant. Let K be a level that is free: Γ ∩ gKg⁻¹ is trivial for every g, where Γ is the
group of rational points. Let N ≠ 0 be a natural number in the different of E, f the number of
infinite places, and M at least n·f plus the number of boxes of κ in columns of height below n. If
B ≥ C^(6M), where C = 2Nfn is `New.Space.shortBasisConst` E n N, the forms fixed by K are spanned
by the B-short ones. -/
lemma span_isShort_eq_top {K : Subgroup (Gf E n)} [IsLevel K] [Nonempty n]
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    {N M : ℕ} [NeZero N] (hN_diff : ↑N ∈ differentIdeal ℤ (𝓞 E))
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ (Fintype.card n) ≤ M) {B : ℝ}
    (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    span ℂ {φ : levelSpace (algFormRep κ e) K | IsShort B φ.val} = ⊤ := by
  -- At a free level a form is a sum of delta forms, one for each class `c`. So it suffices to
  -- find, for each `c`, a spanning set of vectors that are integral at `c` and short.
  refine top_unique fun φ _ ↦ ?_
  rw [← (freeLevelEquiv _ _ 1 free Quot.out_eq).left_inv φ]
  refine sum_mem fun c _ ↦ ?_
  -- `Y g` is a short basis of the lattice of `g`: `g⁻¹ * Y g` is integral, the entries are small.
  choose Y hY_int hY_le using exists_short_basis_stdSpace (E := E) (n := n) hN_diff
  -- The vectors are `A *ᵥ weylEval n κ y`, all entries of `y` roots of unity. `A` is the action of
  -- `Y c` (through the embeddings `weightEmbedding`) in weight `κ`, times the determinants of short
  -- bases for the powers `c ^ e τ`, which absorb the determinant part of the weight; `A f` is its
  -- image under `f`.
  let A {R : Type} [NormedField R] (f : ℂ →+* R) :
      Matrix (WeylIndexFamily (fun _ ↦ n) κ) (WeylIndexFamily (fun _ ↦ n) κ) R :=
    (∏ τ, ((Y (c.out ^ e τ)).map (weightEmbedding f τ)).det) •
      weylRep κ 0 fun τ ↦ (Y c.out).map (weightEmbedding f τ)
  have map_A {R : Type} [NormedField R] (f : ℂ →+* R) (y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ) :
      f ∘ (A (.id _) *ᵥ weylEval _ κ y) = A f *ᵥ weylEval _ κ (f ∘ y) := by
    simp [funext_iff, A, Units.smul_def, f.map_det, weylRep_map, weylEval, mulVec_apply_eq_sum,
      map_eval]
  -- Integral: `c⁻¹` moves the vector to `weylRep κ 0 (c⁻¹ * Y c)` applied to integer polynomials in
  -- `y`, times the determinants of the integral matrices `(c ^ e τ)⁻¹ * Y (c ^ e τ)`.
  have ev_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ)
      (hy : ∀ x, ‖(ιₚ (y x) : ℂ_[p])‖ ≤ 1) :
      weylGauge κ e c.out (A (.id _) *ᵥ weylEval _ κ y) ≤ 1 := by
    rw [weylGauge, map_A]
    exact norm_weylRep_mulVec_det_smul_weylEval_le_one (hY_int _) (fun τ ↦ hY_int _) hy
  -- Short, as all entries of all conjugates of `Y` are at most the constant of the short bases.
  have h_card : Fintype.card n ≤ shortBasisConst E n N := by
    refine Nat.le_of_dvd (Nat.pos_of_neZero _) ?_
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ev_le (σ : ℂ →+* ℂ) (y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ) (hy : ∀ x, ‖σ (y x)‖ ≤ 1) :
      weylNormSq (σ ∘ (A (.id _) *ᵥ weylEval _ κ y)) ≤ B := by
    rw [map_A]
    exact weylNormSq_det_smul_weylRep_mulVec_weylEval_le (Nat.cast_le.2 h_card) hM hB
      (fun τ ↦ hY_le _ (weightEmbedding σ τ)) (fun τ ↦ hY_le _ (weightEmbedding σ τ)) hy
  -- The evaluation vectors span (`GL.ext_weylEval`), and their images under `A` are short.
  have h_zero : (mkQ (span ℂ {φ : levelSpace (algFormRep κ e) K | IsShort B φ.val}) ∘ₗ
      deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) c.out) ∘ₗ
      (A (.id _)).mulVecLin = 0 := by
    -- For each `k > 0` some complex number has order `k`.
    have infinite : {z : ℂ | 0 < orderOf z}.Infinite := (Set.Ioi_infinite 0).preimage
      fun k hk ↦ ⟨_, (Complex.isPrimitiveRoot_exp k hk.ne').eq_orderOf.symm⟩
    refine GL.ext_weylEval 0 (fun y hy _ ↦ ?_) infinite
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, mkQ_apply, Quotient.mk_eq_zero]
    -- The entries of y are roots of unity, hence of absolute value 1 in every normed field.
    have norm_le {R : Type} [NormedField R] (f : ℂ →+* R) (x : (Σ _ : InfinitePlace E, n) × ℕ) :
        ‖f (y x)‖ ≤ 1 := (f.isOfFinOrder (by simpa using hy x)).norm_eq_one.le
    exact subset_span <| isShort_deltaForm free (fun p _ _ ↦ ev_int p y (norm_le _))
      fun σ ↦ ev_le σ y (norm_le _)
  -- As `A` is invertible, every delta form at `c` lies in the span of the short forms.
  have h_unit : IsUnit (A (.id ℂ)) := ((Group.isUnit _).map _).smul _
  have h_surj : Function.Surjective (A (.id ℂ)).mulVecLin :=
    mulVec_surjective_iff_isUnit.2 h_unit
  rw [← LinearMap.zero_comp (A (.id _)).mulVecLin, LinearMap.cancel_right h_surj] at h_zero
  exact (Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h_zero _)

end Colmez.Short
