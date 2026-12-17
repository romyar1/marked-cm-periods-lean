import ColmezArithmetic.IntrinsicComparison
import ColmezArithmetic.GeometricPeriod

/-! # Corollary on the component height of an induced marked type -/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

def intrinsicHeights : Heights := fun _ _ _ _ => componentHeight

private theorem intrinsic_transfer (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (τ : E →ₐ[ℚ] K) :
    ∀ F : Overfield ((ω.comp j).comp τ), (ω.comp j).comp τ ∈ S.val →
    2 * componentHeight (F.induce S) F.lift - 2 * componentHeight S ((ω.comp j).comp τ) =
      Real.log (rootDiscr F.L / rootDiscr E) := by
  intro F ht
  obtain ⟨M⟩ := exists_marked_splitting ω j τ F
  obtain ⟨A,_,ha⟩ := compatible_models E K (ω.comp j) S τ
  obtain ⟨B,_,hb⟩ := compatible_models F.L M.M (ω.comp M.ι) (F.induce S) M.ρ
  have h₀ : τ ∈ Set.range A.τ := by rw [A.covers]; exact ht
  have h₁ : M.ρ ∈ Set.range B.τ := by
    rw [B.covers]
    change (ω.comp M.ι).comp M.ρ ∈ (F.induce S).val
    rwa [M.lift,F.induce_lift]
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨k,hk⟩ := h₁
  have h := compatible_induction ω M B A hb ha (i := k) (k := i)
    (by rw [hk,hi,M.square])
  rw [← componentHeight_eq B hb,← componentHeight_eq A ha,hk,hi,M.lift] at h
  exact sub_eq_of_eq_add' h

theorem induced_component_height {τ : E →ₐ[ℚ] ℂ} (F : Overfield τ) (ht : τ ∈ S.val) :
    2 * componentHeight (F.induce S) F.lift - 2 * componentHeight S τ =
      Real.log (rootDiscr F.L / rootDiscr E) := by
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have h := intrinsic_transfer (S := S) ω (splittingMap E ω) (splitMark τ)
  rw [splitMark_spec] at h
  exact h F ht

theorem induced_component_different {τ : E →ₐ[ℚ] ℂ} (F : Overfield τ) (ht : τ ∈ S.val) :
    letI := F.incl.toAlgebra
    2 * componentHeight (F.induce S) F.lift - 2 * componentHeight S τ =
      Real.log ((differentIdeal (𝓞 E) (𝓞 F.L)).absNorm : ℝ) / Module.finrank ℚ F.L := by
  let := F.incl.toAlgebra
  exact (induced_component_height F ht).trans (log_rootDiscr_ratio E F.L)

variable [IsCMField K]
theorem RepresentsPeriods.induced {P : Functional (K ≃ₐ[ℚ] K)}
    (hp : RepresentsPeriods η P) : InducedComparison η P (conductor K) intrinsicHeights := by
  intro T ht F
  have hc : ComponentIdentity P (conductor K) (markedAt η T) (componentHeight T η) (rootDiscr K) := by
    rw [ComponentIdentity,hp.2 T ht,markedPeriod_degree ht,periodFromDegree,markedAt_split]
    have h : conductor (galoisClosureC K)
        (marked (splitType (galoisClosureC K).val T) (splitMark η)) =
        conductor K (marked (splitType η T) (AlgHom.id ℚ K)) :=
      conductor_at_closure (η := η) (AlgHom.id ℚ K) (S := T) ht
    rw [h]
    ring
  exact extend_component hc (induced_component_height F ht)

end Colmez
