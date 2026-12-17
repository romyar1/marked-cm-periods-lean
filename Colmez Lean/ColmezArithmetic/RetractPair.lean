import ColmezArithmetic.RetractDescent
import ColmezArithmetic.RetractDual
import ColmezArithmetic.RetractImage
import ColmezArithmetic.RetractCarrier
import ColmezArithmetic.Summand

/-!
# Integral models of both summands over a single extension

Lift the two idempotents to the same number ring. Their images are
projectively uniformized schemes and have dual lattices at the
distinguished embedding.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {m n : ℕ} {e : Fin m → E →ₐ[ℚ] L} {r : Fin n → Fin m} {σ : L →+* ℂ}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (U : CMExponential A (e ∘ r) σ Λ) (P : PeriodSummand r Δ Λ)

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1800000 in
theorem carrier_of_endomorphism (hA : Projective (fibre σ A))
    {ε : A ⟶ A} (hε : IsAdditive ε) (he : ∀ z, U.u z ≫ ε = U.u (P.f (P.g z))) :
    CarriesLattice e σ Δ := by
  let := U.lattice
  have := P.full
  obtain ⟨X,hX,mX,ι,ρ,hι,hρ,hi,hp⟩ := U.split_summand P hε he
  obtain ⟨V,_,hv⟩ := U.summand (Δ := Δ) P.f P.g P.left P.into P.back P.forward ι ρ hi hp hA
  exact ⟨X,hX,mX,⟨V⟩,hv⟩

variable {F : IntermediateField ℚ ℂ} [NumberField F] (φ : L →+* F)
    (W : CMExponential A (e ∘ r) (F.val.toRingHom.comp φ) Λ)

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1900000 in
theorem carrier_over (hA : Projective (fibre (F.val.toRingHom.comp φ) A))
    (ho : W.ProjectorOver (P.f.comp P.g) F) :
    CarriesLattice (fun i => φ.toRatAlgHom.comp (e i)) F.val.toRingHom Δ := by
  let := φ.toAlgebra
  obtain ⟨ε,hε,he⟩ := projector_lift _ φ W ho
  exact carrier_of_endomorphism (e := fun i => φ.toRatAlgHom.comp (e i)) (r := r)
    (W.baseChange φ F.val.toRingHom) P (projective_over φ hA) hε he

include U P in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2200000 in
theorem dual_carriers (hA : Projective (fibre σ A))
    (hd : (ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ = Λ) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (φ : L →+* F),
      F.val.toRingHom.comp φ = σ ∧
      CarriesLattice (fun i => φ.toRatAlgHom.comp (e i)) F.val.toRingHom Δ ∧
      CarriesLattice (fun i => φ.toRatAlgHom.comp (e i)) F.val.toRingHom
        ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Δ) := by
  let Q := P.dual_on_host hd
  have h := (U.projector_over (P.f.comp P.g) hA (fun z hz => P.into _ (P.back z hz))).and
    (U.projector_over (Q.f.comp Q.g) hA (fun z hz => Q.into _ (Q.back z hz)))
  obtain ⟨F',hF,φ',hφ,h₁,h₂⟩ := h.with_embedding σ
  subst σ
  exact ⟨F',hF,φ',rfl,carrier_over P φ' U hA h₁,carrier_over Q φ' U hA h₂⟩

end Colmez.CMExponential
