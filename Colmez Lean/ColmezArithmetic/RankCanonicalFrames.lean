import ColmezArithmetic.RankDoubleTensor
import ColmezArithmetic.StagePairFrame

/-!
# The pair frames with the canonical finite comparison

The graded row supplies the geometry and its equivariance. Only
the initial period and the two analytic coefficient identities
are used as inputs to the stage constructor.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (hf : a.FillingRoom x) [WeilData s.L] [Fact l.N.Prime]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ)

local notation "G" => s.chosenRow hx l hc

set_option maxHeartbeats 1400000 in
def pairFrames_of_laws (h₀ : s.InitialPeriodFormula hx l hc hf)
    (hm : (G).Middle M B g σ (s.canonicalEvaluation hx l hc))
    (hl : (G).Last M B g σ (s.canonicalEvaluation hx l hc)) :
    s.PairFrames hx l hc hf M B g σ where
  pairs := (G).canonicalGeometry
  equivariant := (G).canonical_intertwines
  initial := h₀
  middle := hm
  last := hl

end Colmez.ChosenBottom.Stage
