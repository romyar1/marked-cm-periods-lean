import ColmezArithmetic.ExtensionBaseConjugate

/-!
# Simultaneous conjugate dual pairs, fixed at the chosen fibre

At the distinguished embedding the family uses the original two
exponentials. At the other embeddings it retains the conjugate frame
and polarisation of the specified auxiliary projective line.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ₀ Λ)
    (V : CMExponential B e σ₀ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2100000 in
theorem conjugate_family [IsCMField E] (hi : Function.Injective e)
    (sm : SmoothOfRelativeDimension n A.hom) (sm' : SmoothOfRelativeDimension n B.hom)
    {J : Type} [Finite J] {N : LineBundle (fibre σ₀ A).left J}
    (hn : N.IsProjEmbedding (fibre σ₀ A).hom) (hp : N.picClass.ParallelogramLaw)
    (hB : Projective (fibre σ₀ B)) (s : (L →+* ℂ) → ℂ ≃+* ℂ)
    (hs : ∀ σ x, s σ (σ₀ x) = σ x) :
    ∃ (Γ₀ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)) (U' : ∀ σ, CMExponential A e σ (Γ₀ σ))
      (V' : ∀ σ, CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Γ₀ σ))),
      (U' σ₀).u = U.u ∧ (V' σ₀).u = V.u ∧
      ∀ σ, σ ≠ σ₀ →
        letI : ModuleObj ℤ (fibre σ₀ A) := New.instModuleObjInt
        letI : ModuleObj ℤ (fibre σ₀ B) := New.instModuleObjInt
        letI : ModuleObj ℤ (fibre σ A) := New.instModuleObjInt
        letI : ModuleObj ℤ (fibre σ B) := New.instModuleObjInt
        ERH.VacuumDescent.CubicalFibreModel.IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 L) L))
        (σ := σ.comp (algebraMap (𝓞 L) L)) (s σ) N
        (projection σ₀ A) (projection σ₀ B) (projection σ A) (projection σ B)
        U.uniform V.uniform (U' σ).uniform (V' σ).uniform := by
  choose Γ₀ U' V' hd using fun σ =>
    U.conjugate_pair_with_data V hi sm sm' hn hp hB σ (s σ) (hs σ)
  let P (σ : L →+* ℂ) := Σ Δ : Submodule ℤ (Fin n → ℂ),
    CMExponential A e σ Δ × CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Δ)
  let d (σ : L →+* ℂ) : P σ :=
    if h : σ = σ₀ then h.symm ▸ (⟨Λ,U,V⟩ : P σ₀) else ⟨Γ₀ σ,U' σ,V' σ⟩
  have h₀ : d σ₀ = ⟨Λ,U,V⟩ := by
    unfold d
    rw [dite_eq_left (rfl : σ₀ = σ₀)]
  refine ⟨fun σ => (d σ).1,fun σ => (d σ).2.1,fun σ => (d σ).2.2,?_,?_,?_⟩
  · exact congrArg (fun p : P σ₀ => p.2.1.u) h₀
  · exact congrArg (fun p : P σ₀ => p.2.2.u) h₀
  · intro σ hσ
    have h : d σ = ⟨Γ₀ σ,U' σ,V' σ⟩ := dite_eq_right hσ
    dsimp only
    rw [h]
    exact hd σ

end Colmez.CMExponential
