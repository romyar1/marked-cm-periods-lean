import ColmezArithmetic.IntegralHodge
import ColmezArithmetic.EigenStability
import ColmezArithmetic.TypeEnumeration
import ColmezArithmetic.PeriodLattice

/-!
# CM models from primitive paired charts and integral Hodge embeddings

The input consists of the two uniformizations, primitive coordinates,
a polarized isogeny and the integral Hodge summands. The type labels
are enumerated in the splitting field. Neither a generator of either
Lie lattice nor an index computation belongs to the input.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K]

def HodgeChart.Primitive {L : Type} [Field L] [NumberField L] {n : ℕ}
    (C : HodgeChart L n) : Prop :=
  ∀ (i : Fin n) (y : L), Pi.single i y ∈ C.lattice ↔ y ∈ (algebraMap (𝓞 L) L).range

structure EigenModel (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) where
  L : Type
  [fieldL : Field L]
  [numberL : NumberField L]
  φ : K →ₐ[ℚ] L
  splits : E →ₐ[ℚ] K
  C : HodgeChart L (typeDimension η Φ)
  D : HodgeChart L (typeDimension η Φ)
  pair : C.Paired D
  isogeny : HodgeChart.Isogeny C D (fun i => φ.comp (typeLabel η Φ i))
  eigen : ∀ a i j, i ≠ j → isogeny.m a i j = 0
  eigen' : ∀ a i j, i ≠ j → isogeny.m' a i j = 0
  primitive : C.Primitive
  primitive' : D.Primitive
  hodge : IntegralHodge _ C.lattice (isogeny.stable eigen)
  hodge' : IntegralHodge _ D.lattice (isogeny.stable' eigen')

attribute [instance] EigenModel.fieldL EigenModel.numberL

namespace EigenModel
variable {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} [IsGalois ℚ K] (A : EigenModel η Φ)

def model : CMModel η Φ where
  L := A.L
  φ := A.φ
  n := typeDimension η Φ
  size := typeDimension_eq η Φ A.splits
  τ := typeLabel η Φ
  distinct := typeLabel_injective η Φ
  covers := typeLabel_range η Φ
  C := A.C
  D := A.D
  frame := frame_of_integral _ A.C.lattice (A.isogeny.stable A.eigen) A.C.fg A.hodge A.primitive
  frame' := frame_of_integral _ A.D.lattice (A.isogeny.stable' A.eigen') A.D.fg A.hodge' A.primitive'
  pair := A.pair
  isogeny := A.isogeny

theorem eigenchart : A.model.Eigenchart := A.eigen

theorem dual_height : A.D.height = A.C.height := A.model.height_dual

end EigenModel
end Colmez
