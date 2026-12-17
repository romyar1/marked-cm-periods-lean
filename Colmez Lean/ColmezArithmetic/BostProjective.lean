import ColmezArithmetic.GraphFibre
import ColmezArithmetic.SeparationWeilTorus
import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-!
# Projectivity of a marked torus from a positive theta system
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.CartesianMonoidalCategory
open New.ThetaTori ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

variable {A X : Over (Spec (of ℂ))} [IsAbelianScheme A] [IsAbelianScheme X]
  {E : Type} [Field E] [CMType E] [WeilData E]

theorem projective_of_iso (i : A ≅ X) [IsAdditive i.hom] (hp : CMExponential.Projective X) :
    CMExponential.Projective A := by
  obtain ⟨J,hJ,L,he,hs⟩ := hp
  refine ⟨J,hJ,L.pull i.hom.left,?_,?_⟩
  · simpa only [Over.w] using he.comp i.hom.left
  · rw [← Pic.pull_picClass]
    intro T x y
    simp only [Pic.atPoint,← Pic.pull_comp,← Over.comp_left,AddMonObj.add_comp,
      AddGrpObj.sub_comp,AddMonObj.zero_comp]
    exact hs (x ≫ i.hom) (y ≫ i.hom)

set_option maxHeartbeats 950000 in
theorem projective_of_theta (t : ProjectiveTorus E)
    (U : Uniformisation A (TorusSpace E)) (hl : U.lattice = realLattice E Unit)
    {I : Type} [Finite I] {N : LineBundle A.left I}
    {B : RealComplexForm (TorusSpace E)} [IsPosRiemann B]
    {χ : TorusSpace E → ℂ} {θ : TorusSpace E → I → ℂ}
    (hθ : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (hp : N.picClass.ParallelogramLaw) : CMExponential.Projective A := by
  obtain ⟨X,hX,hO,J,hJ,M,V,hM,hm,_,_,hv⟩ := t
  obtain ⟨i,⟨hadd,_⟩,_⟩ := existsUnique_iso_of_thetaSystem U V (hl.trans hv.symm)
    hθ hp hM hm
  exact projective_of_iso i ⟨J,hJ,M,hM,hm⟩

end Colmez.Vacuum
