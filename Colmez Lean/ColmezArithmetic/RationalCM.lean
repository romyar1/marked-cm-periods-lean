import ColmezArithmetic.PeriodUniqueness
import ColmezArithmetic.PeriodEntry
import SharedLean.FunctionSubspace

/-!
# The rational space CM⁰

The domain is the rational span of the constant function and the
balanced rational class functions on finite Galois CM quotients of
the absolute Galois group. On each quotient it is enough to use
the marks through any one fixed embedding.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.ScalarRelations Submodule
open scoped Classical
namespace Colmez
abbrev AbsoluteAut := Qbar ≃ₐ[ℚ] Qbar
abbrev RationalClass := AbsoluteAut → ℚ

def FromCMQuotient (f : RationalClass) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsCMField K)
    (j : K →ₐ[ℚ] Qbar) (u : (K ≃ₐ[ℚ] K) → ℂ),
    IsClass u ∧ (conjugation K).Balanced u ∧ castValues ℚ ℂ f = pullAlong j u

def CMZero : Submodule ℚ RationalClass := span ℚ {f | f = 1 ∨ FromCMQuotient f}

def tateClass : CMZero := ⟨1, subset_span (show (1 : RationalClass) = 1 ∨ _ from Or.inl rfl)⟩

theorem tateClass_cast : castValues ℚ ℂ tateClass.val = 1 := by
  funext g
  exact map_one (algebraMap ℚ ℂ)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

def rationalAt (j : K →ₐ[ℚ] Qbar) (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType K) : RationalClass :=
  rationalMark j (splitType η T) (AlgHom.id ℚ K)

omit [IsCMField K] in
theorem rationalAt_split (j : K →ₐ[ℚ] Qbar) (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType K) :
    castValues ℚ ℂ (rationalAt j η T) = pullAlong j (marked (splitType η T) (AlgHom.id ℚ K)) :=
  rationalMark_cast _ _ _

theorem rationalAt_cast (j : K →ₐ[ℚ] Qbar) (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType K) :
    castValues ℚ ℂ (rationalAt j η T) = pullAlong j (markedAt η T) := by
  rw [markedAt_split,rationalAt_split]

theorem rationalAt_cm (j : K →ₐ[ℚ] Qbar) (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType K) :
    FromCMQuotient (rationalAt j η T) :=
  ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,j,markedAt η T,
    av_class _,⟨1,(conjugation K).marked_pair (typeEquiv K η T) 1⟩,rationalAt_cast j η T⟩

def cmMark (j : K →ₐ[ℚ] Qbar) (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType K) : CMZero :=
  ⟨rationalAt j η T,subset_span (Or.inr (rationalAt_cm j η T))⟩

def generatorsAt (ω : Qbar →ₐ[ℚ] ℂ) : Set RationalClass :=
  {f | f = 1 ∨ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (_ : IsCMField L) (j : L →ₐ[ℚ] Qbar) (T : EmbeddingType L),
        ω.comp j ∈ T.val ∧ f = rationalAt j (ω.comp j) T}

theorem cmZero_span (ω : Qbar →ₐ[ℚ] ℂ) : CMZero = span ℚ (generatorsAt ω) := by
  apply le_antisymm
  · apply span_le.mpr
    intro f hf
    apply mem_of_annihilators ℂ
    intro P hP
    have h1 : P 1 = 0 := by
      rw [← tateClass_cast]
      exact hP 1 (subset_span (show (1 : RationalClass) ∈ generatorsAt ω from Or.inl rfl))
    rcases hf with rfl | ⟨L,_,_,_,_,j,u,hc,hb,he⟩
    · exact (congrArg P tateClass_cast).trans h1
    rw [he]
    change periodOn P j u = (0 : Functional (L ≃ₐ[ℚ] L)) u
    refine agree_at_types (ω.comp j) h1 (fun T ht => ?_) hc hb
    have hg : rationalAt j (ω.comp j) T ∈ generatorsAt ω :=
      Or.inr ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,j,T,ht,rfl⟩
    have hv := hP _ (subset_span hg)
    rw [rationalAt_cast] at hv
    exact hv
  · apply span_le.mpr
    intro f hf
    rcases hf with rfl | ⟨L,_,_,_,_,j,T,_,rfl⟩
    · exact tateClass.property
    exact (cmMark j (ω.comp j) T).property

end Colmez
