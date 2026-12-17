import ColmezArithmetic.SeparationWeilProjectionBase
import ColmezArithmetic.SeparationWeilAxisExponential
import ColmezArithmetic.PrimitiveEigen
import ColmezArithmetic.TypeEnumeration
import ColmezArithmetic.BostBaseChange

/-!
# Geometric input for the marked CM stage

A primitive integral chart and the complex marking belong to the same
scheme. The distinguished exponential is recorded before taking any
conjugates. Its kernel is self-dual for the Hodge pairing.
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

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2400000 in
structure Preparation where
  T : IntermediateField ℚ ℂ
  [fieldT : NumberField T]
  ψ : K →ₐ[ℚ] T
  compatible : ∀ y : K, (ψ y : ℂ) = η y
  Q : Over (Spec (of ℂ))
  [abelianQ : IsAbelianScheme Q]
  [actionQ : ModuleObj (𝓞 E) Q]
  projective : CMExponential.Projective Q
  u : Uniformisation Q (TorusSpace E)
  lat : u.lattice = realLattice E Unit
  action : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z
  I : Type
  [finiteI : Fintype I]
  line : LineBundle Q.left I
  signed : SignedLine u line
  A : Over (Spec (of (𝓞 T)))
  [abelianA : IsAbelianScheme A]
  [actionA : ModuleObj (𝓞 E) A]
  fibre : MarkedLine E Q line.picClass A T.val.toRingHom
  smooth : SmoothOfRelativeDimension m A.hom
  P : PrimitiveEigen A (fun i => ψ.comp (typeLabel η S i))
  b : InfinitePlace E ≃ Fin m
  hb : ∀ v, η.comp (typeLabel η S (b v)) = (Φ v).toRatAlgHom
  Λ : Submodule ℤ (Fin m → ℂ)
  dual : (ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ = Λ
  U : CMExponential A (fun i => ψ.comp (typeLabel η S i)) T.val.toRingHom Λ
  proj : ∀ z, atGeneric (O := ℂ) u.expMap z ≫ fibre.p.left =
    (U.u (CMExponential.placeCoordinates b z)).left

attribute [instance] Preparation.fieldT Preparation.abelianQ Preparation.actionQ
  Preparation.finiteI Preparation.abelianA Preparation.actionA

end Colmez.PairedModel
