import ColmezArithmetic.SeparationLiftOrbit
import ColmezArithmetic.RankGeometricTensor
import ColmezArithmetic.RankTripleFrame
import ColmezArithmetic.SeparationIntegralPrincipal

/-!
# Building the upper tensor at the marked coefficient of the line

All edge normalizations come from the same principal frame. The
chosen row and its pairs determine the finite comparison and the
translated vacuum expansion of the tensor.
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

set_option maxHeartbeats 1300000 in
structure PairFrames where
  pairs : ∀ i : Fin (m x / 2), (G).PairGeometry i
  equivariant : (G).Intertwines ((G).finiteMap pairs)
  initial : s.InitialPeriodFormula hx l hc hf
  middle : (G).Middle M B g σ ((G).evaluated ((G).splitEvaluation ((G).finiteMap pairs)))
  last : (G).Last M B g σ ((G).evaluated ((G).splitEvaluation ((G).finiteMap pairs)))

variable (P : s.PrincipalFrames M B g σ hB) (J : s.PairFrames hx l hc hf M B g σ)
local notation "c₀" => s.tensorPowers (P.coefficient σ)

include J in
set_option maxHeartbeats 1700000 in
theorem frame_tensor :
    ∃ (T₀ : s.Tensor hx l hc M B g σ c₀) (w : AuxChoice x (s.JointResidues hx l hc) → ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧ s.PairIdentities hx l hc hf M B g σ c₀ T₀ ∧
      s.analyticTensor hx l hc M B g σ c₀ T₀ =
        s.translatedSum hx l hc w (s.selectedVacua hx l hc c₀ (s.jointVectors hx l hc)) :=
  s.tensor_of_geometry hx l hc hf M B g σ c₀ J.pairs
    (fun _ _ => pow_ne_zero _ (P.coefficient_ne σ)) J.initial J.middle J.last
    J.equivariant

variable (ha : ArchSize a.Q x) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)

omit [Fact l.N.Prime] in
set_option maxHeartbeats 1500000 in
theorem row_of_pairs (hp : s.PairIdentities hx l hc hf M B g σ c T₀) :
    s.RowInput hx l hc hf (s.action hx l hc) ha (s.integral hx l hc M B g σ c T₀) := by
  intro B₀ hB₀ hadm
  obtain ⟨q,d,z,hs,ht,hd⟩ := s.rows_of_pair_identities hx l hc hf M B g σ c T₀ hp B₀ hB₀ hadm
  exact ⟨q,(G).comparison_integral ha (s.action hx l hc) M B g σ c T₀ q.t₀ q.g d hs ht hd⟩

end Colmez.ChosenBottom.Stage
