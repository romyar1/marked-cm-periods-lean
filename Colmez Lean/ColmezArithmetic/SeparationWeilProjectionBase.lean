import ColmezArithmetic.SeparationWeilSignedClass
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.CM.Colmez.BaseChangePeriodDatum

/-!
# Retaining the marked line through an enlargement of the base

Base change preserves the rigidification and the specified comparison
of Picard classes on the original complex variety.
-/
noncomputable section
open New New.Variety New.Arakelov New.ModelDescent AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NumberField CommRingCat
open scoped Classical
namespace Colmez
variable {K L T : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field T] [NumberField T]

theorem common_field (η : K →ₐ[ℚ] ℂ) (σ : L →+* ℂ) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (ψ : K →ₐ[ℚ] F) (κ : L →ₐ[ℚ] F),
      (∀ x : K, (ψ x : ℂ) = η x) ∧ (∀ x : L, (κ x : ℂ) = σ x) := by
  let X := η.fieldRange
  let Y := σ.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ X :=
    FiniteDimensional.of_surjective η.equivFieldRange.toLinearMap η.equivFieldRange.surjective
  have : FiniteDimensional ℚ Y := FiniteDimensional.of_surjective
    σ.toRatAlgHom.equivFieldRange.toLinearMap σ.toRatAlgHom.equivFieldRange.surjective
  let F := X ⊔ Y
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  have : NumberField F := {}
  exact ⟨F,inferInstance,(IntermediateField.inclusion (show X ≤ F from le_sup_left)).comp
    η.equivFieldRange.toAlgHom,(IntermediateField.inclusion (show Y ≤ F from le_sup_right)).comp
    σ.toRatAlgHom.equivFieldRange.toAlgHom,fun _ => rfl,fun _ => rfl⟩

structure MarkedLine (E : Type) [Field E] [NumberField E]
    (Q : Over (Spec (of ℂ))) [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    (c : Pic Q.left) (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (σ : L →+* ℂ) where
  p : (Over.map (complexBase σ)).obj Q ⟶ A
  cartesian : IsGroupBaseChange (R := 𝓞 E) _ p
  J : Type
  M : LineBundle A.left J
  r : J → PointFn (Spec (of (𝓞 L)))
  rigid : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left).IsFrame r
  marked : (M.pull p.left).picClass = c

namespace MarkedLine
variable {E : Type} [Field E] [NumberField E]
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {c : Pic Q.left} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {σ : L →+* ℂ} (D : MarkedLine E Q c A σ)

include D in
set_option maxHeartbeats 1500000 in
theorem extend (κ : L →ₐ[ℚ] T) (τ : T →+* ℂ) (hk : ∀ x, τ (κ x) = σ x) :
    letI := κ.toAlgebra
    Nonempty (MarkedLine E Q c ((Over.pullback (intBase L T)).obj A) τ) := by
  let := κ.toAlgebra
  let b := intBase L T
  let B := (Over.pullback b).obj A
  let π : B.left ⟶ A.left := pullback.fst A.hom b
  let o : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A := 0
  let z : Over.mk (𝟙 (Spec (of (𝓞 T)))) ⟶ B := 0
  let t : Over.mk b ⟶ Over.mk (𝟙 (Spec (of (𝓞 L)))) :=
    Over.homMk b (Category.comp_id _)
  have hz : z.left ≫ π = b ≫ o.left := by
    have eq := (isGroupBaseChange_counit (O := 𝓞 E) (A := A) b).push_zero (Category.id_comp b)
    exact congrArg Over.Hom.left (eq.trans (comp_zero t).symm)
  have hb : complexBase τ ≫ b = complexBase σ := by
    rw [show b = intBase L T from rfl,complexBase_comp_intBase]
    exact congrArg complexBase (RingHom.ext hk)
  obtain ⟨q,hq,he⟩ := factor_linear_base_change _ _ hb D.cartesian
  refine ⟨⟨q,hq,D.J,D.M.pull π,fun i => (D.r i).pull b,?_,?_⟩⟩
  · change ((D.M.pull π).pull z.left).IsFrame _
    rw [← LineBundle.pull_comp,hz,LineBundle.pull_comp]
    exact D.rigid.pull b
  · rw [← LineBundle.pull_comp,show q.left ≫ π = D.p.left from he]
    exact D.marked

end MarkedLine
end Colmez
