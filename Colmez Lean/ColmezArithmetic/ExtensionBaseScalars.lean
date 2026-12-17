import ColmezArithmetic.GraphFibre
import ColmezArithmetic.PresentedPair
import New.Derivatives.Vacuum.ComplexFibreHeight

/-!
# Scalar actions on the projective fibres

At the specified embedding the original exponential identifies each
integral scalar with the same diagonal action on the complex fibre.
The adjoint is the scalar obtained by CM conjugation.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical ComplexConjugate
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ Λ)

set_option maxHeartbeats 950000 in
theorem fibre_scalar (a : 𝓞 E) (x : Fin n → ℂ) :
    U.uniform.expMap (fun i => σ (e i a) * x i) =
      U.uniform.expMap x ≫ (a • 𝟙 (fibre σ A)) := by
  let h := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  have hα : (a • 𝟙 (fibre σ A)).left ≫ (projection σ A).left =
      (projection σ A).left ≫ (a • 𝟙 A).left := h.smul_id_comp a
  have ha := U.action a x
  rw [show (Matrix.diagonal fun i => σ (e i a)).mulVec x =
    (fun i => σ (e i a) * x i) from funext fun i => Matrix.mulVec_diagonal _ _ _,
    smul_eq_comp_smul_id] at ha
  apply pointMap.injective
  apply Over.OverMorphism.ext
  rw [pointMap_left,pointMap_left,Over.comp_left,Category.assoc,hα,← Category.assoc]
  change (U.fibreMap _).left ≫ _ = ((U.fibreMap x).left ≫ _) ≫ _
  rw [U.fibre_left,U.fibre_left]
  exact congrArg CommaMorphism.left ha

theorem scalar_inverse {S : Scheme.{0}} (A : Over S) [AddObj A] [ModuleObj (𝓞 E) A]
    (a : 𝓞 E) (ha : a ≠ 0) :
    ∃ (b : 𝓞 E) (m : ℕ), m ≠ 0 ∧ (a • 𝟙 A) ≫ (b • 𝟙 A) = m • 𝟙 A := by
  let m := (Ideal.span {a}).absNorm
  obtain ⟨b,hb⟩ : ∃ b : 𝓞 E, b * a = m :=
    Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem _)
  refine ⟨b,m,by simp [m,ha],?_⟩
  rw [ModuleObj.comp_smul,Category.comp_id,smul_smul,hb,Nat.cast_smul_eq_nsmul]

theorem conjugate_scalar [IsCMField E] (a : 𝓞 E) :
    ∃ b : 𝓞 E, ∀ φ : E →+* ℂ, φ b = conj (φ a) := by
  let c := IsCMField.complexConj E
  exact ⟨RingOfIntegers.mapRingHom c.toRingEquiv.toRingHom a,
    fun φ => IsCMField.complexEmbedding_complexConj E φ a⟩

end Colmez.CMExponential
