import ColmezArithmetic.RankOuterFrame

/-!
# Tensor construction with prescribed splitting coordinates

The two analytic pair identities use the actual string shift.
The finite input requires a splitting with the prescribed middle
and isotropic coordinates and its transformation on the frames.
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

def outerFrames (P : ∀ i : Fin (m x/2), (G).OuterSplitting i) (i : Fin (m x/2)) :
    (G).StringFrame i := (G).outerFrame i (P i)

set_option maxHeartbeats 2000000 in
theorem tensor_of_splittings (P : ∀ i : Fin (m x/2), (G).OuterSplitting i)
    (hP : (G).MatricesCompatible (s.outerFrames hx l hc P)) (hc₀ : ∀ r < m x, c r ≠ 0)
    (h₀ : s.InitialPeriodFormula hx l hc h)
    (hm : (G).Middle M B g σ₀
      ((G).evaluated ((G).splitEvaluation ((G).finiteMap ((G).stringFrames (s.outerFrames hx l hc P))))))
    (hl : (G).Last M B g σ₀
      ((G).evaluated ((G).splitEvaluation ((G).finiteMap ((G).stringFrames (s.outerFrames hx l hc P)))))) :
    ∃ (T₀ : s.Tensor hx l hc M B g σ₀ c) (w : AuxChoice x (s.JointResidues hx l hc) → ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧ s.PairIdentities hx l hc h M B g σ₀ c T₀ ∧
      s.analyticTensor hx l hc M B g σ₀ c T₀ =
        s.translatedSum hx l hc w (s.selectedVacua hx l hc c (s.jointVectors hx l hc)) :=
  s.tensor_of_strings hx l hc h M B g σ₀ c (s.outerFrames hx l hc P) hP hc₀ h₀ hm hl

end Colmez.ChosenBottom.Stage
