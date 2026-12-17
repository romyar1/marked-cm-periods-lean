import ColmezArithmetic.RetractPair
import ColmezArithmetic.RetractLabels
import ColmezArithmetic.RetractType

/-!
# A height of the original type from a self-dual induced type

Restrict the integral action and group the equal labels. The primitive
line in each block gives an integral idempotent. Its Hermitian adjoint
gives the second scheme required for the dual period datum.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.MarkedSplitting
open Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F) (S : EmbeddingType E)
    {L : Type} [Field L] [NumberField L] (ψ : M.M →ₐ[ℚ] L)
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 F.L) A]
    {σ : L →+* ℂ}
    {Λ : Submodule ℤ (Fin (typeDimension (ω.comp M.ι) (F.induce S)) → ℂ)}

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2300000 in
theorem dual_height
    (U : CMExponential A (fun i => ψ.comp (typeLabel (ω.comp M.ι) (F.induce S) i)) σ Λ)
    (hA : CMExponential.Projective (fibre σ A))
    (hdual : (ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ = Λ) :
    ∃ h, DualHeight (ω.comp j) S h := by
  obtain ⟨r,hr,he⟩ := M.restricted_labels S
  let e := fun i => (ψ.comp M.incl).comp (typeLabel (ω.comp j) S i)
  have res (i) : (ψ.comp (typeLabel (ω.comp M.ι) (F.induce S) i)).comp F.incl = e (r i) :=
    congrArg (fun z => ψ.comp z) (he i)
  obtain ⟨Δ,⟨P⟩⟩ := U.restriction_summand F.incl r (e := e) res hr
    (typeDimension_eq (ω.comp M.ι) (F.induce S) M.ρ) (typeDimension_eq (ω.comp j) S τ)
  let W := U.restricted F.incl r (e := e) res
  let := CMExponential.restrictAction F.incl A
  obtain ⟨L',_,φ,_,ha,hb⟩ := CMExponential.dual_carriers (e := e) (r := r) W P hA hdual
  exact dual_height_of_carriers (ω.comp j) S τ (φ.toRatAlgHom.comp (ψ.comp M.incl))
    L'.val.toRingHom Δ ha hb

end Colmez.MarkedSplitting
