import ColmezArithmetic.SeparationRayReciprocity
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility

/-!
# The idelic Artin symbol at a ramified real place

Global-local compatibility takes the idele with a single negative
component to conjugation on the chosen complex embedding.
-/
noncomputable section
open NumberField TauCeti.NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
namespace Colmez.Ray
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsAbelianGalois F K]

theorem idele_sign (v : InfinitePlace F) (w : InfinitePlace K) [w.LiesOver v]
    (hw : w.IsRamified F) :
    ComplexEmbedding.IsConj w.embedding (ideleClassArtinMap F K
      (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1))) := by
  have he : ideleClassArtinMap F K (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1)) =
      complexConjugationAt F w hw := by
    apply Group.Abelianization.of_injective
    rw [of_ideleClassArtinMap F K IsSepClosed.lift,
      IdeleClassGroup.ofCompletion_apply,globalArtinMap_infiniteLocal]
    exact infiniteLocalArtinAt_eq_complexConjugationAt v w hw (by norm_num)
  rw [he]
  exact isConj_complexConjugationAt F w hw

end Colmez.Ray
