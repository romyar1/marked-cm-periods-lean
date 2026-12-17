import ColmezArithmetic.SeparationWeilSignedClass
import Lib.CM.Colmez.BaseChangePeriodDatum

/-!
# Integral realization of the marked complex variety

The auxiliary projective system, marked principal line, and exact
physical uniformization are all retained on one complex group.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety AlgebraicGeometry CategoryTheory NumberField CommRingCat
open scoped Classical
namespace Colmez

def IntegralFibre (E : Type) [Field E] [CMType E]
    (Q : Over (Spec (of ℂ))) [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q] (c : Pic Q.left) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →+* ℂ)
    (B : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B)
    (q : (Over.map (complexBase σ)).obj Q ⟶ B)
    (J : Type) (N : LineBundle B.left J) (r : J → PointFn (Spec (of (𝓞 L)))),
    IsGroupBaseChange (R := 𝓞 E) _ q ∧
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) B.hom ∧
    (N.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B).left).IsFrame r ∧
    (N.pull (-𝟙 B).left).IsIsomorphic N ∧ N.picClass.ParallelogramLaw ∧
    (N.pull q.left).picClass = c

def IntegralSignedModel (E : Type) [Field E] [CMType E] [WeilData E] : Prop :=
  ∃ (Q : Over (Spec (of ℂ))) (_ : IsAbelianScheme Q) (_ : ModuleObj (𝓞 E) Q)
    (J : Type) (_ : Finite J) (N : LineBundle Q.left J)
    (v : Uniformisation Q (InfinitePlace E × Unit → ℂ))
    (I : Type) (_ : Fintype I) (L : LineBundle Q.left I),
    N.IsProjEmbedding Q.hom ∧ N.picClass.ParallelogramLaw ∧
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) Q.hom ∧
    (∀ (a : 𝓞 E) z, v.expMap (fun i => Φ i.1 (a : E) * z i) = a • v.expMap z) ∧
    v.lattice = realLattice E Unit ∧ SignedLine v L ∧ IntegralFibre E Q L.picClass

end Colmez
