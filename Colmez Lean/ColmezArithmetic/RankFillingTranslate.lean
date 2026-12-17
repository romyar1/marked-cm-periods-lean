import ColmezArithmetic.RankFillingBlocks
import New.Spanning.Unfolding.SquareExpansion
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The unitary representation on the Bessel coordinates

The translation formulas adapt Axiom Math,
`New/Spanning/Unfolding/Moments.lean`, lines 159–163, 184–225,
242–249 and 260–267 at revision c578e9b1 under Apache 2.0. See
`third_party/erh-totally-real`. We package the resulting operator
as a linear isometric equivalence for the Gram estimate.
-/

noncomputable section
open New New.Filling Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical

namespace Colmez.RankFilling

attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [ok : S.IsAdmissible]


variable (S) in
noncomputable def translate (s : S.ResidueGL) :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  toEuclideanLin <| of fun x y ↦
    star (S.amplitudeSum .full (S.ratMiddle E).besselS x.1 s y.1 (x.2, y.2) / S.unipotentCovolume)

lemma translate_apply [LocallyUnramifiedCM E] {γ : S.G E} {c c' : S.Classes}
    {s : S.ResidueGL} (hγ : γ ∈ besselS) (hγ_over : γ ∈ S.termsOver c s c')
    {M : Matrix S.BesselCoord S.BesselCoord ℂ}
    (hM : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      S.besselFn .full (S.ratToInf γ * y) = M *ᵥ S.besselFn .full y)
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (i : S.BesselCoord) :
    translate S s φ (c, i) = ∑ j : S.BesselCoord, star (M i j) * φ (c', j) := by
  classical
  simp [translate, mulVec, dotProduct, sum_prod_type,
    amplitudeSum_besselS_apply hγ hγ_over hM, apply_ite, ite_div, S.unipotentCovolume_pos.ne']

lemma translate_one [LocallyUnramifiedCM E] : translate S 1 = 1 := by
  ext φ ⟨c, i⟩
  have h_over : (1 : S.G E) ∈ S.termsOver c 1 c := (S.classUnipotent c).one_mem.2
  rw [translate_apply (one_mem _) h_over (M := 1) (by simp)]
  simp [Matrix.one_apply, apply_ite]

lemma translate_mul [LocallyUnramifiedCM E] {s t : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselS) (ht : t ∈ S.reducedImage besselS) :
    translate S (s * t) = translate S s * translate S t := by
  -- If `γ` lies over `(c, s, c')` and `δ` over `(c', t, c'')`, then `γ δ` is over `(c, s t, c'')`.
  ext φ ⟨c, i⟩
  obtain ⟨c', γ, hγ, hγ_over⟩ := exists_besselS_mem_termsOver c hs
  obtain ⟨c'', δ, hδ, hδ_over⟩ := exists_besselS_mem_termsOver c' ht
  obtain ⟨M, -, hM⟩ := exists_unitary_besselFn_mul (side := .full) hγ
  obtain ⟨N, -, hN⟩ := exists_unitary_besselFn_mul (side := .full) hδ
  have hMN (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.besselFn .full (S.ratToInf (γ * δ) * y) = (M * N) *ᵥ S.besselFn .full y := by
    rw [map_mul, mul_assoc, hM, hN, mulVec_mulVec]
  have h_matrix : translate S (s * t) φ (c, i) =
      ∑ k : S.BesselCoord, star ((M * N) i k) * φ (c'', k) :=
    translate_apply (mul_mem hγ hδ) (termsOver.mul hγ_over hδ_over) hMN φ i
  rw [h_matrix, mul_apply_eq_comp, translate_apply hγ hγ_over hM]
  simp only [translate_apply hδ hδ_over hN, Matrix.mul_apply, star_sum, star_mul', sum_mul,
    mul_sum, mul_assoc]
  exact sum_comm

lemma adjoint_translate [LocallyUnramifiedCM E] (s : S.ResidueGL) :
    (translate S s).adjoint = translate S s⁻¹ := by
  classical
  rw [translate, translate, ← toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext x y
  -- The block at `(c', s⁻¹, c)` is the adjoint of that at `(c, s, c')`.
  simp [amplitudeSum_besselS_inv y.1 x.1 s]

theorem translate_unitary [LocallyUnramifiedCM E] {s : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselS) :
    ∃ u : Coordinates S ≃ₗᵢ[ℂ] Coordinates S, ∀ x, translate S s x = u x := by
  have hr : translate S s * translate S s⁻¹ = 1 := by
    rw [← translate_mul hs (inv_mem hs), mul_inv_cancel, translate_one]
  have hl : translate S s⁻¹ * translate S s = 1 := by
    rw [← translate_mul (inv_mem hs) hs, inv_mul_cancel, translate_one]
  let e : Coordinates S ≃ₗ[ℂ] Coordinates S := LinearEquiv.ofLinearMap (translate S s) (translate S s⁻¹) hr hl
  have he (x y : Coordinates S) : ⟪e x, e y⟫_ℂ = ⟪x,y⟫_ℂ := by
    change ⟪translate S s x, translate S s y⟫_ℂ = _
    rw [← LinearMap.adjoint_inner_right, adjoint_translate, ← mul_apply_eq_comp, hl,
      one_apply_eq_self]
  exact ⟨e.isometryOfInner he,fun _ ↦ rfl⟩

end Colmez.RankFilling
