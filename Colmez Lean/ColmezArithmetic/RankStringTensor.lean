import ColmezArithmetic.RankStringMatrices

/-!
# Constructing the tensor from the two blocks of each string pair

The analytic inputs concern only the initial period and the local
interior and endpoint identities. The finite geometric inputs are
the lifts on the two outer rows and the action on the splitting.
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
theorem tensor_of_strings (F : ∀ i : Fin (m x/2), (G).StringFrame i)
    (hF : (G).MatricesCompatible F) (hc₀ : ∀ r < m x, c r ≠ 0)
    (h₀ : s.InitialPeriodFormula hx l hc h)
    (hm : (G).Middle M B g σ₀
      ((G).evaluated ((G).splitEvaluation ((G).finiteMap ((G).stringFrames F)))))
    (hl : (G).Last M B g σ₀
      ((G).evaluated ((G).splitEvaluation ((G).finiteMap ((G).stringFrames F))))) :
    ∃ (T₀ : s.Tensor hx l hc M B g σ₀ c) (w : AuxChoice x (s.JointResidues hx l hc) → ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧ s.PairIdentities hx l hc h M B g σ₀ c T₀ ∧
      s.analyticTensor hx l hc M B g σ₀ c T₀ =
        s.translatedSum hx l hc w (s.selectedVacua hx l hc c (s.jointVectors hx l hc)) :=
  s.tensor_of_geometry hx l hc h M B g σ₀ c ((G).stringFrames F) hc₀ h₀ hm hl
    ((G).string_intertwines F hF)

end Colmez.ChosenBottom.Stage
