import ColmezArithmetic.SeparationTracePair
import ColmezArithmetic.RetractLabels
import ColmezArithmetic.PeriodAlignment
import ColmezArithmetic.Betti

/-!
# Trace pairs at the chosen exponential maps of two CM models

The restriction of a label is computed over the splitting fields first.
At any pair of compatible complex embeddings the whole trace construction
then uses precisely the lattices of the supplied exponential maps.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.MarkedSplitting
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp M.ι) (F.induce S)) (A : CMModel (ω.comp j) S)

omit [IsCMField E] in
theorem model_restriction :
    ∃ r : Fin B.n → Fin A.n, ∀ i, (B.τ i).comp F.incl = M.incl.comp (A.τ (r i)) := by
  have h (i) : ∃ k, (B.τ i).comp F.incl = M.incl.comp (A.τ k) := by
    obtain ⟨b,hb,he⟩ := M.restricts S (B.τ i) (B.mark i)
    rw [← A.covers] at hb
    obtain ⟨k,rfl⟩ := hb
    exact ⟨k,he⟩
  choose r hr using h
  exact ⟨r,hr⟩

variable (σB : B.L →+* ℂ) (σA : A.L →+* ℂ)
    (hcomp : ∀ x, σB (B.φ (M.incl x)) = σA (A.φ x))

include hcomp in
omit [IsCMField E] [IsGalois ℚ K] in
theorem trace_restriction (r : Fin B.n → Fin A.n)
    (hr : ∀ i, (B.τ i).comp F.incl = M.incl.comp (A.τ (r i))) :
    ∀ i x, B.labelAt σB i (F.incl x) = A.labelAt σA (r i) x := by
  intro i x
  exact (congrArg (fun y => σB (B.φ y)) (AlgHom.congr_fun (hr i) x)).trans (hcomp _)

include hcomp in
set_option maxHeartbeats 1200000 in
theorem trace_pair {Λ : Submodule ℤ (Fin B.n → ℂ)} {Δ : Submodule ℤ (Fin A.n → ℂ)}
    [ModuleObj (𝓞 F.L) B.C.A] [ModuleObj (𝓞 E) A.C.A]
    (U : CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σB Λ)
    (V : CMExponential A.C.A (fun i => A.φ.comp (A.τ i)) σA Δ) :
    letI := F.incl.toAlgebra
    ∃ r : Fin B.n → Fin A.n, Function.Surjective r ∧
      (∀ i, (B.τ i).comp F.incl = M.incl.comp (A.τ (r i))) ∧
      ∀ p : ℕ, p.Prime → ∃ f u γ, TraceColumn.Pair (B.labelAt σB) (A.labelAt σA) r Λ Δ p f u γ := by
  let := F.incl.toAlgebra
  obtain ⟨r,hr⟩ := M.model_restriction B A
  have hres := M.trace_restriction B A σB σA hcomp r hr
  have hτ := B.paired_labels σB
  have hσ := A.paired_labels σA
  let := U.lattice
  let := V.lattice
  exact ⟨r,fun l => (TraceColumn.fibre_trace _ _ r hτ hσ hres l).1,hr,
    TraceColumn.exists_pair _ _ r hτ hσ hres U.stable V.stable⟩

end Colmez.MarkedSplitting

namespace Colmez
variable {E B L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field B] [NumberField B] [IsCMField B] [Field L] [NumberField L]

theorem dualLabel_restrict (ρ : B →ₐ[ℚ] L) (ι : E →ₐ[ℚ] B) :
    (dualLabel ρ).comp ι = dualLabel (ρ.comp ι) := by
  apply AlgHom.ext
  intro x
  let σ : B →+* ℂ := Classical.choice inferInstance
  exact congrArg ρ (σ.injective ((IsCMField.complexEmbedding_complexConj B σ (ι x)).trans
    (IsCMField.complexEmbedding_complexConj E (σ.comp ι.toRingHom) x).symm))

theorem dualLabel_restrict_eq (ι : E →ₐ[ℚ] B) {ρ τ : B →ₐ[ℚ] L}
    (h : ρ.comp ι = τ.comp ι) : (dualLabel ρ).comp ι = (dualLabel τ).comp ι := by
  rw [dualLabel_restrict,dualLabel_restrict,h]

end Colmez
