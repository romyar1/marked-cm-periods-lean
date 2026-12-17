import ColmezArithmetic.ExtensionBaseDual

/-!
# Heights specified at one complex place

The two schemes carry the indicated CM actions. Only a single
embedding, a pair of projective systems and a dual pair of
exponential lattices are specified.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {m : ℕ}

def CarriesLattice (e : Fin m → E →ₐ[ℚ] L) (σ : L →+* ℂ)
    (Δ : Submodule ℤ (Fin m → ℂ)) : Prop :=
  ∃ (A : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
    Nonempty (CMExponential A e σ Δ) ∧ CMExponential.Projective (fibre σ A)

variable (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E)
local notation "dimT" => typeDimension η S

def DualHeight (h : ℝ) : Prop :=
  ∃ (_ : E →ₐ[ℚ] K) (L : Type) (_ : Field L) (_ : NumberField L) (ψ : K →ₐ[ℚ] L)
    (σ : L →+* ℂ) (Δ : Submodule ℤ (Fin dimT → ℂ))
    (A : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
    Nonempty (CMExponential A (fun i => ψ.comp (typeLabel η S i)) σ Δ) ∧
    CMExponential.Projective (fibre σ A) ∧
    CarriesLattice (fun i => ψ.comp (typeLabel η S i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Δ) ∧ h = faltingsHeight A

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1500000 in
theorem DualHeight.realized [IsCMField E] [IsGalois ℚ K] {h : ℝ} (hh : DualHeight η S h) :
    RealizedHeight η S h := by
  obtain ⟨ρ,L,_,_,ψ,σ,Δ,A,_,_,⟨U⟩,hA,⟨B,_,_,⟨V⟩,hB⟩,rfl⟩ := hh
  exact RealizedHeight.of_dual_pair η S ρ ψ σ Δ U V hA hB

theorem dual_height_of_carriers (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L) (σ : L →+* ℂ)
    (Δ : Submodule ℤ (Fin dimT → ℂ))
    (ha : CarriesLattice (fun i => ψ.comp (typeLabel η S i)) σ Δ)
    (hb : CarriesLattice (fun i => ψ.comp (typeLabel η S i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Δ)) :
    ∃ h, DualHeight η S h := by
  obtain ⟨A,_,_,U,hA⟩ := ha
  exact ⟨faltingsHeight A,ρ,L,_,_,ψ,σ,Δ,A,_,_,U,hA,hb,rfl⟩

end Colmez
