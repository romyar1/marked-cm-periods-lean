import ColmezArithmetic.IntrinsicSign
import ColmezArithmetic.MeasuredPeriod
import ColmezArithmetic.RectAbsolute

/-!
# The comparison and the period formula at one mark

The geometric period is a logarithm of a measured Betti period ratio
with the two projected ideals and the different taken into account.
The comparison and the lower bound have no averaged input. Equality
at every mark of a field only uses the average on its normal closure.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

theorem markedPeriod_realization {τ : E →ₐ[ℚ] ℂ} (ht : τ ∈ S.val) :
    ∃ (A : CMModel (galoisClosureC E).val S) (i : Fin A.n) (b : A.Betti),
      A.Compatible ∧ A.τ i = splitMark τ ∧ b.IsRational ∧
      markedPeriod S τ = (b.markedLog i : ℂ) := by
  obtain ⟨A,i,ha,hi,_⟩ := componentHeight_spec ht
  obtain ⟨b,hb⟩ := A.exists_rational_betti ha.1
  have e : (galoisClosureC E).val.comp (A.τ i) = τ := by rw [hi]; rfl
  exact ⟨A,i,b,ha,hi,hb,(congrArg (markedPeriod S) e).symm.trans (markedPeriod_eq_log A ha b i)⟩

theorem component_comparison (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) (ht : τ ∈ S.val) :
    let F := galoisClosureC E
    let a : (F ≃ₐ[ℚ] F) → ℂ := marked (splitType F.val S) (splitMark τ)
    2 * (componentHeight S τ : ℂ) = threshold (artinZ F 1) a (rootDiscr E) +
      2 * (artinZ F 0 (dual a) - markedPeriod S τ) := by
  obtain ⟨A,i,ha,hi,he⟩ := componentHeight_spec ht
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have aux {j : galoisClosureC E →ₐ[ℚ] Qbar}
      (B : CMModel (ω.comp j) S) (hb : B.Compatible) (k : Fin B.n) :
      2 * (B.C.part B.D k : ℂ) =
        threshold (artinZ (galoisClosureC E) 1) (marked (splitType (ω.comp j) S) (B.τ k))
          (rootDiscr E) +
        2 * (artinZ (galoisClosureC E) 0 (dual (marked (splitType (ω.comp j) S) (B.τ k))) -
          markedPeriod S ((ω.comp j).comp (B.τ k))) := by
    rw [B.component_threshold k,markedPeriod_error B hb]
  have hc := aux (j := splittingMap E ω)
  rw [splittingMap_spec] at hc
  have h := hc A ha i
  rw [hi,← he] at h
  exact h

theorem marked_period_formula (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) (ht : τ ∈ S.val)
    (hm : MeanFormula (galoisClosureC E)) :
    markedPeriod S τ = artinZ (galoisClosureC E) 0
      (dual (marked (splitType (galoisClosureC E).val S) (splitMark τ))) := by
  obtain ⟨A,i,ha,hi,_⟩ := componentHeight_spec ht
  have h := ComponentPositive.error_zero (component_positive IsAlgClosed.lift)
    compatible_models hm A ha i
  rw [markedPeriod_error A ha,hi,sub_eq_zero] at h
  exact h.symm

end Colmez
