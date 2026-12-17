import ColmezArithmetic.SeparationWeilPairedMetric
import ColmezArithmetic.ExtensionBaseFamily

/-!
# A marked dual family with a specified polarization

At the initial embedding the chosen self-dual exponential is retained
on both sides. At every other embedding the two period systems carry
the conjugacy relation for the supplied projective polarization.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM
open scoped Classical
namespace Colmez.PairedModel
attribute [local instance 2000] New.instModuleObjInt
open Vacuum.Refinement ERH.VacuumDescent.CubicalFibreModel
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A]
    [ModuleObj (𝓞 E) A] {σ₀ : L →+* ℂ}

private theorem dual_copy {n : ℕ} {e : Fin n → E →ₐ[ℚ] L}
    {Λ Δ : Submodule ℤ (Fin n → ℂ)} (U : CMExponential A e σ₀ Λ) (h : Δ = Λ) :
    ∃ V : CMExponential A e σ₀ Δ, V.u = U.u ∧ V.uniform = U.uniform := by
  subst Δ
  exact ⟨U,rfl,rfl⟩

variable (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E) (ψ : K →ₐ[ℚ] L)
local notation "m" => typeDimension η S
local notation "d" => fun i => ψ.comp (typeLabel η S i)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2700000 in
theorem exists_data [IsCMField E]
    (hd : 2 * m = Module.finrank ℚ E) (sm : SmoothOfRelativeDimension m A.hom)
    (P : PrimitiveEigen A d) (hf : CyclicFrame d (lieLattice A P.z))
    {Λ : Submodule ℤ (Fin m → ℂ)} (U : CMExponential A d σ₀ Λ)
    (hdual : (ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ = Λ)
    {J : Type} [Finite J] {N : LineBundle (fibre σ₀ A).left J}
    (hn : N.IsProjEmbedding (fibre σ₀ A).hom) (hp : N.picClass.ParallelogramLaw)
    (s : (L →+* ℂ) → ℂ ≃+* ℂ) (hs : ∀ σ x, s σ (σ₀ x) = σ x) :
    ∃ D : Data η S ψ A, D.chart = P ∧ (D.first σ₀).u = U.u ∧ (D.second σ₀).u = U.u ∧
      ∀ σ, σ ≠ σ₀ → IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 L) L))
        (σ := σ.comp (algebraMap (𝓞 L) L)) (s σ) N
        (projection σ₀ A) (projection σ₀ A) (projection σ A) (projection σ A)
        U.uniform U.uniform (D.first σ).uniform (D.second σ).uniform := by
  obtain ⟨V,hv,hu⟩ := dual_copy U hdual
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  obtain ⟨Γ₀,X,Y,hx,hy,conj⟩ := U.conjugate_family V hi sm sm hn hp
    ⟨J,inferInstance,N,hn,hp⟩ s hs
  refine ⟨⟨hd,sm,P,hf,Γ₀,X,Y⟩,rfl,hx,hy.trans hv,?_⟩
  rw [hu] at conj
  exact conj

end Colmez.PairedModel
