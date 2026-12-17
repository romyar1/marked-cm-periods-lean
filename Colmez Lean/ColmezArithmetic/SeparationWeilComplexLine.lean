import ColmezArithmetic.SeparationWeilSignedClass
import New.Derivatives.Vacuum.PhysicalThetaCube

/-!
# The signed polarizing line on the chosen projective torus

Projective theta coordinates of consecutive powers provide a line on
the chosen complex abelian variety. The quotient presentation gives
the cubical law and the Rosati pairing for the full CM order.
-/
noncomputable section
open New New.Space New.Variety New.ThetaTori NumberField AlgebraicGeometry CategoryTheory CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.VacuumDescent.AppellHumbertLine
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ))

theorem exists_signedLine (lat : u.lattice = realLattice E Unit)
    {J : Type} [Finite J] {N : LineBundle A.left J}
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I), SignedLine u L := by
  obtain ⟨I,hI,L,F,t,hq,ha,hs,hk,ht,haut,hr⟩ :=
    exists_signedThetaQuotient_on_projective_halfIdeal u lat emb par
  have hc := hq.cubeLaw u emb par
  have hp : L.picClass.ParallelogramLaw :=
    .of_cubeLaw_of_isSymmetric hc (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr hs))
  refine ⟨I,hI,L,hq,ha,hc,hp,?_,hs,hk,F,t,ht,haut,hr⟩
  intro a T x y
  exact hq.pairing_cm u act emb par a x y

end Colmez
