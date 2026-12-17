import ColmezArithmetic.GraphBasis

/-!
# Simultaneous integral lifts in both directions

A single finite field suffices for the two entire lattices of diagonal
homomorphisms. We use only the projective uniformizations at the
specified embedding of the starting field.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {Λ Λ' : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (U : ∀ σ, CMExponential A e σ (Λ σ)) (V : ∀ σ, CMExponential B e σ (Λ' σ))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2300000 in
theorem common_extensions (hd : 2 * n = Module.finrank ℚ E) (σ : L →+* ℂ)
    (hA : Projective (fibre σ A)) (hB : Projective (fibre σ B)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (φ : L →+* F),
      F.val.toRingHom.comp φ = σ ∧
      let W := (U (F.val.toRingHom.comp φ)).baseChange φ F.val.toRingHom
      let W' := (V (F.val.toRingHom.comp φ)).baseChange φ F.val.toRingHom
      W.ExtendDiagonal W' ∧ W'.ExtendDiagonal W := by
  have h := ((U σ).basis_over (V σ) hd hA hB).and ((V σ).basis_over (U σ) hd hB hA)
  obtain ⟨F,hF,φ,hφ,h₁,h₂⟩ := h.with_embedding σ
  refine ⟨F,hF,φ,hφ,?_⟩
  rw [← hφ] at h₁ h₂
  exact ⟨BasisOver.extensions φ _ _ h₁,BasisOver.extensions φ _ _ h₂⟩

end Colmez.CMExponential
