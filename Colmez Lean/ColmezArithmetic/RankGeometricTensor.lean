import ColmezArithmetic.RankProjectionExpansion
import ColmezArithmetic.RankLocalPairs

/-!
# Constructing the integral tensor from neighboring-lattice data

The output uses the canonical family of residue lifts of the two
upper arrows. The hypotheses consist of the initial period identity,
the two kinds of local analytic identity, and the action on the
finite projection. No coefficient expansion or level condition on
the resulting tensor is required as input.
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


set_option maxHeartbeats 2000000 in
theorem tensor_of_geometry (P : ∀ i : Fin (m x/2), (G).PairGeometry i)
    (hc₀ : ∀ r < m x, c r ≠ 0)
    (h₀ : s.InitialPeriodFormula hx l hc h)
    (hm : (G).Middle M B g σ₀ ((G).evaluated ((G).splitEvaluation ((G).finiteMap P))))
    (hl : (G).Last M B g σ₀ ((G).evaluated ((G).splitEvaluation ((G).finiteMap P))))
    (he : (G).Intertwines ((G).finiteMap P)) :
    ∃ (T₀ : s.Tensor hx l hc M B g σ₀ c) (w : AuxChoice x (s.JointResidues hx l hc) → ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧ s.PairIdentities hx l hc h M B g σ₀ c T₀ ∧
      s.analyticTensor hx l hc M B g σ₀ c T₀ =
        s.translatedSum hx l hc w (s.selectedVacua hx l hc c (s.jointVectors hx l hc)) := by
  choose C _ hv using (G).projected_expansion P c hc₀
  exact s.tensor_of_local_pairs hx l hc h M B g σ₀ c ((G).splitEvaluation ((G).finiteMap P))
    (s.jointVectors hx l hc) C h₀ hm hl
    ((G).joint_split M B g σ₀ _ ((G).finiteMap_mem P) he)
    ((G).joint_level M B g σ₀ _ ((G).finiteMap_mem P) he) hv

end Colmez.ChosenBottom.Stage
