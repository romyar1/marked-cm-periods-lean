import ColmezArithmetic.StagePairFrame
import ColmezArithmetic.RankOuterTensor
import ColmezArithmetic.RankRationalFrame

/-!
# Pair comparisons with field-valued splitting coordinates

Only the middle block and the isotropic block have to be specified.
The adelic changes of basis, the translation and the rank twists are
already accounted for by the string construction.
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
    (σ : B.L →+* ℂ) (hB : B.Eigenchart)

local notation "G" => s.chosenRow hx l hc


def stringsOf (P : ∀ i : Fin (m x / 2), (G).RationalSplitting i) :=
  s.outerFrames hx l hc (fun i => (G).finiteSplitting i (P i))

set_option maxHeartbeats 1550000 in
structure RationalPairs where
  pairs : ∀ i : Fin (m x / 2), (G).RationalSplitting i
  compatible : (G).MatricesCompatible (s.stringsOf hx l hc pairs)
  initial : s.InitialPeriodFormula hx l hc hf
  middle : (G).Middle M B g σ ((G).evaluated ((G).splitEvaluation
    ((G).finiteMap ((G).stringFrames (s.stringsOf hx l hc pairs)))))
  last : (G).Last M B g σ ((G).evaluated ((G).splitEvaluation
    ((G).finiteMap ((G).stringFrames (s.stringsOf hx l hc pairs)))))

set_option maxHeartbeats 1650000 in
def pairFramesOf (J : s.RationalPairs hx l hc hf M B g σ) :
    s.PairFrames hx l hc hf M B g σ :=
  ⟨(G).stringFrames (s.stringsOf hx l hc J.pairs),
    (G).string_intertwines _ J.compatible,J.initial,J.middle,J.last⟩

end Colmez.ChosenBottom.Stage
