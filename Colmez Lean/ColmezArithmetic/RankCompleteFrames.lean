import ColmezArithmetic.RankCanonicalFrames
import ColmezArithmetic.RankCanonicalPair
import ColmezArithmetic.RankInitialSeries

/-!
# Construction of all pair frames from the stage

The initial period is provided by the normalized Poincaré series.
Each later coefficient, up to and including the endpoint, follows
from the same double theta integral.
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

set_option maxHeartbeats 1600000 in
def pairFrames : s.PairFrames hx l hc hf M B g σ :=
  s.pairFrames_of_laws hx l hc hf M B g σ (s.initial_period_formula hx l hc hf)
    ((G).canonical_middle M B g σ) ((G).canonical_last M B g σ)

end Colmez.ChosenBottom.Stage
