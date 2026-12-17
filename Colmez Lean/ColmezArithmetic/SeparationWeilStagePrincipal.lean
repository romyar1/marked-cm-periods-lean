import ColmezArithmetic.SeparationWeilPrincipalization
import ColmezArithmetic.SeparationWeilPrimitiveFrames

/-!
# One finite field of principalization for a marked stage

The marked complex embedding is kept throughout. The field can be
chosen Galois and contain a prescribed coefficient field. Every
further extension gives a primitive integral section of the pulled
theta line.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry CommRingCat Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Poincare
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

section
variable {J : Type} {N : LineBundle B.C.A.left J} {k : J}
    {s M B g σ₀ h}
    (Q : s.FinitePolarization M B g σ₀ h N k)
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    {J' : Type} [Finite J'] {T : LineBundle (Refinement.fibre σ₀ B.C.A).left J'}
    (emb : T.IsProjEmbedding (Refinement.fibre σ₀ B.C.A).hom)
    (aux : T.picClass.ParallelogramLaw)

local notation "D" => s.thetaLine M B (associated N)

include Q marked emb aux in
set_option maxHeartbeats 1600000 in
theorem FinitePolarization.invertible :
    Module.Invertible (𝓞 B.L) ((D).H0 (𝓞 B.L)) := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.FiniteMarking.invertible (E := s.L) (B := B.C) Q (origin_axis marked) emb aux

include Q marked emb aux in
set_option maxHeartbeats 2000000 in
theorem FinitePolarization.principal_extension (H : IntermediateField ℚ ℂ) [NumberField H] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : IsGalois ℚ F) (e : B.L →ₐ[ℚ] F),
      H ≤ F ∧ (∀ x : B.L, (e x : ℂ) = σ₀ x) ∧
      ∀ (R : Type) [Field R] [NumberField R] (j : F →ₐ[ℚ] R),
        ∃ b : Module.Basis Unit (𝓞 R) ((SectionLine.baseLine (D) (j.comp e)).H0 (𝓞 R)),
          SectionLine.Primitive (b ()) := by
  have := FinitePolarization.invertible Q marked emb aux
  obtain ⟨A,_,φ,hφ,ht⟩ := SectionLine.principal_basis (D) σ₀
  let F := galoisClosureC H ⊔ galoisClosureC A
  have : NumberField F := {}
  have hA : A ≤ F :=
    fun z hz => (show galoisClosureC A ≤ F from le_sup_right) (mem_galoisClosureC A A.val.toRingHom ⟨z,hz⟩)
  have hH : H ≤ F :=
    fun z hz => (show galoisClosureC H ≤ F from le_sup_left) (mem_galoisClosureC H H.val.toRingHom ⟨z,hz⟩)
  let i := IntermediateField.inclusion hA
  refine ⟨F,inferInstance,inferInstance,i.comp φ,hH,hφ,?_⟩
  intro R _ _ j
  obtain ⟨b⟩ := ht R (j.comp i)
  exact ⟨b,IntegralSection.basis_survives _ b⟩
end
end Colmez.ChosenBottom.Stage
