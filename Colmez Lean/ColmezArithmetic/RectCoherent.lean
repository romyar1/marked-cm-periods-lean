import ColmezArithmetic.ExtensionBaseFamily
import ColmezArithmetic.SeparationIntegralModel

/-!
# Coherent choices of the two period charts of a CM model

At the distinguished embedding the actual period coordinates are fixed.
At other embeddings both exponentials are read in the same algebraic
charts and their duality is transported by the specified field automorphism.
-/

noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.CMModel
open Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ) (σ₀ : B.L →+* ℂ)

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

def CoherentBy (R : (B.L →+* ℂ) → (ℂ ≃+* ℂ) → Prop) : Prop :=
  letI := B.isogeny.action
  letI := B.isogeny.action'
  ∃ (J : Type) (_ : Finite J) (N : LineBundle (fibre σ₀ B.C.A).left J),
    N.IsProjEmbedding (fibre σ₀ B.C.A).hom ∧ N.picClass.ParallelogramLaw ∧
    ∃ (Λ : Submodule ℤ (Fin B.n → ℂ))
      (U : CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σ₀ Λ)
      (V : CMExponential B.D.A (fun i => B.φ.comp (B.τ i)) σ₀
        ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ)),
      IsPeriodDatumOn B.C.A B.C.z σ₀ U.u Λ (Matrix.diagonal (B.C.t σ₀)) (B.C.κ σ₀) ∧
      IsPeriodDatumOn B.D.A B.D.z σ₀ V.u ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ)
        (Matrix.diagonal (B.D.t σ₀)) (B.D.κ σ₀) ∧
      ∀ (σ : B.L →+* ℂ) (s : ℂ ≃+* ℂ), R σ s →
        ∃ (Γ : Submodule ℤ (Fin B.n → ℂ))
          (U' : CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σ Γ)
          (V' : CMExponential B.D.A (fun i => B.φ.comp (B.τ i)) σ
            ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Γ)),
          IsPeriodDatumOn B.C.A B.C.z σ U'.u Γ (Matrix.diagonal (B.C.t σ)) (B.C.κ σ) ∧
          IsPeriodDatumOn B.D.A B.D.z σ V'.u ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Γ)
            (Matrix.diagonal (B.D.t σ)) (B.D.κ σ) ∧
          letI : ModuleObj ℤ (fibre σ₀ B.C.A) := New.instModuleObjInt
          letI : ModuleObj ℤ (fibre σ₀ B.D.A) := New.instModuleObjInt
          letI : ModuleObj ℤ (fibre σ B.C.A) := New.instModuleObjInt
          letI : ModuleObj ℤ (fibre σ B.D.A) := New.instModuleObjInt
          IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 B.L) B.L))
            (σ := σ.comp (algebraMap (𝓞 B.L) B.L)) s N
            (projection σ₀ B.C.A) (projection σ₀ B.D.A) (projection σ B.C.A) (projection σ B.D.A)
            U.uniform V.uniform U'.uniform V'.uniform

def Coherent : Prop :=
  B.CoherentBy σ₀ (fun σ s => ∀ x, s (σ₀ x) = σ x)

def CoherentAlong (a : (B.L →+* ℂ) → ℂ ≃+* ℂ) : Prop :=
  B.CoherentBy σ₀ (fun σ s => σ ≠ σ₀ ∧ s = a σ)

end Colmez.CMModel
