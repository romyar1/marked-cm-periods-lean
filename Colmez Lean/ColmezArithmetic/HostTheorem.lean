import ColmezArithmetic.HostParameters
import ColmezArithmetic.TwoHostTheorem

/-! The period and height statements used by the manuscript proofs. -/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez

def AllPeriods (P : AbsolutePeriod) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K] (j : K →ₐ[ℚ] Qbar),
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0)

def AllHeights : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (S : EmbeddingType E),
    (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S

end Colmez
