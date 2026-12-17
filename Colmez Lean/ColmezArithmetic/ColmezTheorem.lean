import ColmezArithmetic.PeriodDescent

/-!
# Global period theorem in the two orders of the defining identity

Only the defining identities on each normal CM field at its own
chosen embedding appear in the specification of the functional.
The comparison theorem recovers the two orders on every compatible
model at every mark in any normal splitting field.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez

def ColmezPeriod (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    (j : K →ₐ[ℚ] Qbar), SatisfiesPeriodIdentities (ω.comp j) (periodOn P j)

variable {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod}

theorem geometricPeriod_iff_colmezPeriod : GeometricPeriod ω P ↔ ColmezPeriod ω P := by
  refine ⟨fun h _ _ _ _ _ j => periodIdentities_iff.mpr (CompatibleRatios.represents h.ratios j),fun h => ?_⟩
  apply CompatibleRatios.geometric
  apply CMCompatibleRatios.compatible
  intro K _ _ _ _ E _ _ _ j T A ha b _ i
  have hp := periodIdentities_iff.mp (h j)
  have hx : b.Symbol (periodOn P j) i 1 1 :=
    (b.symbol_markedLog i _ _ _).mpr
      ((hp.at_mark _ (S := T) (A.mark i)).trans (markedPeriod_eq_log A ha b i))
  exact ⟨1,1,hx,b.opposite_of_normalized i hp.1 hx⟩

theorem ColmezPeriod.at_pair (h : ColmezPeriod ω P)
    {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E] [IsCMField E]
    (j : K →ₐ[ℚ] Qbar) {S : EmbeddingType E} (A : CMModel (ω.comp j) S) (ha : A.Compatible)
    (b : A.Betti) (C : b.Comparison) (i : Fin A.n) (x y : A.Lˣ) :
    C.PairIdentity i x y (periodOn P j) := by
  have hg := geometricPeriod_iff_colmezPeriod.mpr h
  exact (C.pair_iff i x y ha _).mpr ⟨hg.1,hg.2 j S _ (A.mark i)⟩

theorem colmez_theorem
    (avg : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K], YuanZhang K) :
    (∃ P : AbsolutePeriod, ∀ ω : Qbar →ₐ[ℚ] ℂ, ColmezPeriod ω P) ∧
    (∀ (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod), ColmezPeriod ω P →
      ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
        (j : K →ₐ[ℚ] Qbar) (u : (K ≃ₐ[ℚ] K) → ℂ),
        IsClass u → (conjugation K).Balanced u → periodOn P j u = artinZ K 0 (dual u)) ∧
    AllHeights := by
  obtain ⟨⟨P,hP⟩,_,hh⟩ := colmez_of_yuan_zhang avg
  refine ⟨⟨P,fun ω => geometricPeriod_iff_colmezPeriod.mp (hP ω)⟩,?_,hh⟩
  intro ω Q hQ K _ _ _ _ j
  exact (colmez_period_theorem (ω.comp j) (avg K)).2 _ (hQ j)

end Colmez
