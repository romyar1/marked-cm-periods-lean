import ColmezArithmetic.RankGradedRow
import ColmezArithmetic.StageStandard

/-!
# The standard comparison on a fixed graded row

The right-hand side refers only to the chosen geometric construction.
The spaces, grading, normalization, and initial finite point are
supplied by the row itself.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (u : s.ScalarAction hx l hc)
    (ha : ArchSize a.Q x) (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)

def chosenRow : s.GradedRow hx l hc := (s.exists_gradedRow hx l hc).some

set_option maxHeartbeats 1400000 in
def RowInput : Prop :=
  let G := s.chosenRow hx l hc
  ∀ B (hB : s.RealType hx l G.Y G.initial B), (s.fillingData hx l hc h B).IsAdmissible →
    ∃ q : s.StandardPeriod hx l hc h G.Y G.initial (s.latticeScale hx l hc 0) B hB G.initialPoint,
      s.EndpointComparison hx l hc u ha C G.Y G.initial G.compact q.t₀ q.g

set_option maxHeartbeats 1400000 in
theorem standard_of_row (p : s.RowInput hx l hc h u ha C) : s.StandardInput hx l hc h u ha C :=
  let G := s.chosenRow hx l hc
  ⟨G.Y,G.initial,s.latticeScale hx l hc 0,G.compact,G.initialPoint,G.constant,p⟩

end Colmez.ChosenBottom.Stage
