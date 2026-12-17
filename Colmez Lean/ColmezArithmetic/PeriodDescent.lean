import ColmezArithmetic.ColmezFunctional

/-!
# Descent of the defining identities

On a normal CM splitting field, values at its own types through one
embedding already give the measured value at every mark of every
CM subfield. The two changes of root discriminant cancel.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    [Field E] [NumberField E] [IsCMField E] {S : EmbeddingType E}
    {η : K →ₐ[ℚ] ℂ} {P : Functional (K ≃ₐ[ℚ] K)}

omit [IsCMField E] in
theorem marked_normal_induction (η : K →ₐ[ℚ] ℂ) (τ : E →ₐ[ℚ] K) (S : EmbeddingType E) :
    markedAt η ((Rect.normalOver η τ).induce S) = marked (splitType η S) τ := by
  rw [markedAt_split]
  exact marked_preimage (fun ρ : K →ₐ[ℚ] K => ρ.comp τ)
    (fun _ _ => rfl) (splitType η S) (AlgHom.id ℚ K)

theorem markedPeriod_induce_normal (τ : E →ₐ[ℚ] K) (ht : η.comp τ ∈ S.val) :
    markedPeriod ((Rect.normalOver η τ).induce S) η = markedPeriod S (η.comp τ) := by
  let T : EmbeddingType K := (Rect.normalOver η τ).induce S
  have ht' : η ∈ T.val := ht
  have hd : 2 * componentHeight T η - 2 * componentHeight S (η.comp τ) =
      Real.log (rootDiscr K / rootDiscr E) := induced_component_height (Rect.normalOver η τ) ht
  rw [Real.log_div (rootDiscr_pos _).ne' (rootDiscr_pos _).ne'] at hd
  have he := congrArg Complex.ofReal hd
  have hc : conductor (New.galoisClosureC K)
      (marked (splitType (New.galoisClosureC K).val T) (splitMark η)) =
      conductor K (marked (splitType η S) τ) := by
    have h := conductor_at_closure (η := η) (AlgHom.id ℚ K) (S := T) ht'
    rw [← markedAt_split,marked_normal_induction] at h
    exact h
  change markedPeriod T η = _
  rw [markedPeriod_degree ht',markedPeriod_degree ht,periodFromDegree,periodFromDegree,hc,
    conductor_at_closure τ ht]
  push_cast at he
  linear_combination -he / 2

theorem RepresentsPeriods.at_mark (h : RepresentsPeriods η P) (τ : E →ₐ[ℚ] K)
    (ht : η.comp τ ∈ S.val) : P (marked (splitType η S) τ) = markedPeriod S (η.comp τ) := by
  rw [← marked_normal_induction η τ S,h.2 _ ht,markedPeriod_induce_normal τ ht]

end Colmez
