import ColmezArithmetic.ConjDescend
import ColmezArithmetic.ConjEmbedding
import ColmezArithmetic.SeparationWeilPreparation
import ColmezArithmetic.SeparationTripleDescent

/-!
# The original signed polarization on the canonical complex fibre
-/

noncomputable section
namespace Colmez.PairedModel.Preparation

open New New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open Vacuum Vacuum.Refinement
open scoped Classical
variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (P : Preparation η S)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2200000 in
theorem projectivePower :
    let σ₀ := P.T.val.toRingHom
    ∃ (J : Type) (_ : Finite J) (N : LineBundle (Vacuum.Refinement.fibre σ₀ P.A).left J),
      N.IsProjEmbedding (Vacuum.Refinement.fibre σ₀ P.A).hom ∧ N.picClass.ParallelogramLaw ∧
      ∃ d : ℕ, 0 < d ∧ N.picClass = d • (P.fibre.M.pull (projection σ₀ P.A).left).picClass := by
  intro σ₀
  let := P.actionA
  let := P.actionQ
  obtain ⟨_,_,_,emb,par⟩ := P.projective
  obtain ⟨d,hd,J,fin,D,hD,eD⟩ := SignedPower.signed_embedding P.signed P.lat emb par
  have law : D.picClass.ParallelogramLaw := by
    intro T x y
    rw [hD]
    simpa only [Pic.atPoint,map_nsmul,nsmul_add,smul_comm (2 : ℕ) d] using
      congrArg (d • ·) (P.signed.parallelogram x y)
  rw [← P.fibre.marked] at hD
  obtain ⟨N,hN,hp,cls⟩ := SignedPower.descend P.fibre.cartesian eD law hD
  exact ⟨J,fin,N,hN,hp,d,hd,cls⟩

end Colmez.PairedModel.Preparation
