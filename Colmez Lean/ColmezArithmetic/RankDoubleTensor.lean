import ColmezArithmetic.RankDoubleGeometry
import ColmezArithmetic.RankGeometricTensor

/-!
# Tensor construction from the analytic identities

The finite projection, splitting, neighboring lattice, weights,
and transformation laws are supplied by the canonical graded row.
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
    (h : a.FillingRoom x) [WeilData s.L] [Fact l.N.Prime]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)

local notation "G" => s.chosenRow hx l hc

def canonicalEvaluation :=
  (G).evaluated ((G).splitEvaluation ((G).finiteMap (G).canonicalGeometry))

set_option maxHeartbeats 2200000 in
theorem tensor_of_pair_laws (hc₀ : ∀ r < m x, c r ≠ 0)
    (h₀ : s.InitialPeriodFormula hx l hc h)
    (hm : (G).Middle M B g σ₀ (s.canonicalEvaluation hx l hc))
    (hl : (G).Last M B g σ₀ (s.canonicalEvaluation hx l hc)) :
    ∃ (T₀ : s.Tensor hx l hc M B g σ₀ c) (w : AuxChoice x (s.JointResidues hx l hc) → ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧ s.PairIdentities hx l hc h M B g σ₀ c T₀ ∧
      s.analyticTensor hx l hc M B g σ₀ c T₀ =
        s.translatedSum hx l hc w (s.selectedVacua hx l hc c (s.jointVectors hx l hc)) :=
  s.tensor_of_geometry hx l hc h M B g σ₀ c (G).canonicalGeometry hc₀ h₀ hm hl
    (G).canonical_intertwines

end Colmez.ChosenBottom.Stage
