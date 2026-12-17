import ColmezArithmetic.RankRowCut
import ColmezArithmetic.RankRowRestriction
import ColmezArithmetic.RankStageTensor

/-!
# Terminal pairing for the actual upper integral

At an arbitrary tuple the unfolded coefficient is tested on the
definite subgroup. Compact multiplicity one gives a single multiplier
for every tuple and every starting form. The map on tensor chains
uses the genuine iterated upper kernel with the marked splitting.
-/
noncomputable section
open New New.Space New.Grading NumberField SharedLean.CM Matrix MeasureTheory
open scoped Classical InnerProductSpace
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc) (ha : ArchSize a.Q x)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (d : G.Tuples → s.ChainData hx)

local notation "L" => s.upperLifted hx l hc M B g σ₀

def upperRestriction : s.ChainData hx →ₗ[ℂ] s.Source hx l hc →ₗ[ℂ] G.Final :=
  (LinearMap.llcomp ℂ (s.Source hx l hc) (s.UpperForm hx) G.Final (G.restrictForm ha)).comp L

def TopCoefficient : Prop :=
  ∀ ξ : ∀ r, GInf s.L (G.analytic.signs r),
    ∃ t : (s.Input hx (s.diagram hx).m → ℂ) →ₗ[ℂ] ℂ,
      ∀ y φ h, (withSource G.analytic (G.source t₀ φ)).unfoldStage ξ y G.analytic.len le_rfl
          G.finalGrade (G.finalGrade.inclX h) =
        algFormCoeff 1 t (L (d (rowClasses G.analytic G.levelsAt y)) φ)
          (New.G.blockEmb G.block_signs (G.finalGrade.inclX h,1))

set_option maxHeartbeats 1500000 in
theorem pairing_of_coefficient (h : G.TopCoefficient t₀ M B g σ₀ d) :
    G.TopPairing t₀ d (G.upperRestriction ha M B g σ₀) := by
  let := G.terminal_std
  refine terminal_row_pairing G.analytic G.finalGrade (G.final_parameter ha) G.block_signs
    G.final_spans (G.source t₀) (fun y φ ↦ L (d (rowClasses G.analytic G.levelsAt y)) φ)
    (fun y φ ↦ G.upperRestriction ha M B g σ₀ (d (rowClasses G.analytic G.levelsAt y)) φ)
    1 h ?_
  intro y φ a
  rw [one_smul]
  exact (G.restrict_value ha (L (d (rowClasses G.analytic G.levelsAt y)) φ) a).symm

end Colmez.ChosenBottom.Stage.GradedRow
