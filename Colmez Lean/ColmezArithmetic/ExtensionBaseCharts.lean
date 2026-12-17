import ColmezArithmetic.ExtensionBaseDiagonal
import ColmezArithmetic.GraphFibre
import New.Derivatives.Vacuum.ComplexFibreHeight

/-!
# Dual uniformizations need no chosen integral charts

The given uniformizations suffice to compute the original height. Their
CM actions provide diagonal generic charts, and the coordinate axes of
both integral models can be normalized over one common extension.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {Λ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (U : ∀ σ, CMExponential A e σ (Λ σ))

include U in
set_option maxHeartbeats 900000 in
theorem hasHeight (sm : SmoothOfRelativeDimension n A.hom) : HasHeight A := by
  apply hasHeight_of_uniformisation sm
  intro σ
  exact ⟨fibre σ A,inferInstance,projection σ A,
    (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)).toInt,
    ⟨(U σ).uniform⟩⟩

include U in
set_option maxHeartbeats 900000 in
theorem height_pullback (sm : SmoothOfRelativeDimension n A.hom)
    {T : Type} [Field T] [NumberField T] [Algebra L T] :
    faltingsHeight ((Over.pullback (intBase L T)).obj A) = faltingsHeight A :=
  ((hasHeight U sm).baseChange
    (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBase L T)).toInt).2

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {X Y : Over (Spec (of (𝓞 K)))} [IsAbelianScheme X] [IsAbelianScheme Y]
    [ModuleObj (𝓞 E) X] [ModuleObj (𝓞 E) Y]
    {τ : Fin n → E →ₐ[ℚ] K} {Λ₁ Λ₂ : Submodule ℤ (Fin n → ℂ)}
    (u : CMExponential X τ K.val.toRingHom Λ₁) (v : CMExponential Y τ K.val.toRingHom Λ₂)

include u v in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1800000 in
theorem charts (hX : SmoothOfRelativeDimension n X.hom) (hY : SmoothOfRelativeDimension n Y.hom)
    (hi : Function.Injective τ) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hKT : K ≤ T),
      let φ := IntermediateField.inclusion hKT
      letI := φ.toAlgebra
      let b := intBase K T
      Nonempty (PrimitiveEigen ((Over.pullback b).obj X) (fun i => φ.comp (τ i))) ∧
      Nonempty (PrimitiveEigen ((Over.pullback b).obj Y) (fun i => φ.comp (τ i))) := by
  obtain ⟨F,_,hF,h₁⟩ := primitive_eigenchart hX hi u.complexType
  obtain ⟨G,_,hG,h₂⟩ := primitive_eigenchart hY hi v.complexType
  let T := F ⊔ G
  have : FiniteDimensional ℚ T := IntermediateField.finiteDimensional_sup F G
  have : NumberField T := {}
  let := (IntermediateField.inclusion (hF.trans (le_sup_left : F ≤ T))).toAlgebra
  let b := intBase K T
  exact ⟨T,inferInstance,hF.trans le_sup_left,
    h₁ T le_sup_left _ _ (isGroupBaseChange_counit (O := 𝓞 E) (A := X) b),
    h₂ T le_sup_right _ _ (isGroupBaseChange_counit (O := 𝓞 E) (A := Y) b)⟩

end
end Colmez.CMExponential
