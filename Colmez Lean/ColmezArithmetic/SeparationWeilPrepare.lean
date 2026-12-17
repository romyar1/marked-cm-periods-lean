import ColmezArithmetic.SeparationWeilPreparation
import ColmezArithmetic.SeparationWeilPrimitiveProjection
import ColmezArithmetic.SeparationWeilPlaceLabels
import ColmezArithmetic.SeparationWeilSelfDual

/-!
# Constructing the marked geometric input over one number field
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.PairedModel
open Vacuum
variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
    (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E)
local notation "m" => typeDimension η S


section
variable {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {L : Type} [Field L] [NumberField L] {I : Type} [Fintype I] {N : LineBundle Q.left I}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {σ : L →+* ℂ} {u : Uniformisation Q (TorusSpace E)}

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2800000 in
theorem prepare [IsGalois ℚ K]
    (ρ : E →ₐ[ℚ] K) (h : ∀ v : InfinitePlace E, (Φ v).toRatAlgHom ∈ S.val)
    (hq : CMExponential.Projective Q) (lat : u.lattice = realLattice E Unit)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z)
    (signed : SignedLine u N) (D : MarkedLine E Q N.picClass A σ)
    (sm : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom) :
    Nonempty (Preparation η S) := by
  obtain ⟨b,hb⟩ := exists_placeLabels η S ρ h
  have dim : SmoothOfRelativeDimension m A.hom := by
    simpa only [Fintype.card_congr b,Fintype.card_fin] using sm
  obtain ⟨T,_,ψ,X,_,_,hψ,smooth,⟨R⟩,⟨P⟩⟩ :=
    D.primitive_extension dim η (typeLabel η S) (typeLabel_injective η S) b hb u act
  have ha (v : InfinitePlace E) (a : 𝓞 E) :
      T.val.toRingHom ((ψ.comp (typeLabel η S (b v))) a) = Φ v a :=
    (hψ _).trans (AlgHom.congr_fun (hb v) a)
  obtain ⟨U,proj⟩ := CMExponential.of_places (d := fun i => ψ.comp (typeLabel η S i))
    R.cartesian u act b ha
  exact ⟨⟨T,ψ,hψ,Q,hq,u,lat,act,I,N,signed,X,R,smooth,P,b,hb,_,
    CMExponential.placeCoordinates_dual b u lat,U,proj⟩⟩

end
end Colmez.PairedModel
