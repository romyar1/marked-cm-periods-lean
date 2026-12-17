import ColmezArithmetic.GraphDescent
import ColmezArithmetic.GraphFurther

/-!
# Descending homomorphisms of complex fibres to integral models

Given the two integral models, a specified complex homomorphism becomes
an integral homomorphism over a finite extension. The comparison holds
over every larger number field embedded in the same complex numbers.
-/
noncomputable section
open New New.Arakelov New.ModelDescent CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField
namespace Colmez.Graph
variable {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of ℂ))} [IsAbelianScheme X] [IsAbelianScheme Y]
    {i : L →+* ℂ} {p : (Over.map (complexBase i)).obj X ⟶ A}
    {q : (Over.map (complexBase i)).obj Y ⟶ B}
    {V W : Type} [FinComplexSpace V] [FinComplexSpace W]

set_option maxHeartbeats 1800000 in
theorem integral (u : Uniformisation X V) (v : Uniformisation Y W)
    (hp : IsGroupBaseChange (R := ℤ) (complexBase i) p)
    (hq : IsGroupBaseChange (R := ℤ) (complexBase i) q) (f : X ⟶ Y) [IsAdditive f] :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧
      ∀ K : IntermediateField ℚ ℂ, ∀ [NumberField K], F ≤ K →
      ∀ φ : L →+* K, K.val.toRingHom.comp φ = i → Realizes p q f φ K.val.toRingHom := by
  have hi : specMap i ≫ genericBase L = complexBase i := spMap_comp_eq rfl
  obtain ⟨r,hr,er⟩ := factor_linear_base_change _ _ hi hp
  obtain ⟨t,ht,et⟩ := factor_linear_base_change _ _ hi hq
  have hr' := IsGroupBaseChange.forgetAction _ _ hr
  have ht' := IsGroupBaseChange.forgetAction _ _ ht
  obtain ⟨F,hF,ψ,hψ,g,hg,eg⟩ := descend u v hr' ht' f
  have h := realize_generic p q f ψ F.val.toRingHom hψ r t hr' er et g eg
  refine ⟨F,hF,fun K _ hFK φ hφ => ?_⟩
  refine h.further (IntermediateField.inclusion hFK).toRingHom rfl ?_
  exact RingHom.ext fun z => K.val.injective
    ((DFunLike.congr_fun hψ z).trans (DFunLike.congr_fun hφ z).symm)

end Colmez.Graph
