import ColmezArithmetic.SeparationWeilFamilyLine
import ColmezArithmetic.CoherentTransport

/-!
# Compatibility of the model of the marked period family

The supplied lift at each conjugate embedding determines the comparison
at all lifts, including every automorphism fixing the original embedding.
-/
noncomputable section
open New New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)

set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 3400000

theorem family_compatible :
    letI := s.weil.some.data
    ∀ (P : s.WeilPrepared M) (F : P.Family), F.D.model.Compatible := by
  let : WeilData s.L := s.weil.some.data
  intro P F
  let : Finite F.J := F.finiteJ
  let := PairedModel.Preparation.actionA P
  have h := s.family_polarizing_line M P F
  apply F.D.compatible_of_lifts P.compatible h
  intro σ
  by_cases he : σ = P.T.val.toRingHom
  · subst σ
    exact CMExponential.all_lifts_self _ _ h
  apply CMExponential.all_lifts_of_lift _ _ _ _ h (F.compatible σ)
  have hu := CMExponential.uniform_of_point F.first
  have hv := CMExponential.uniform_of_point F.second
  unfold CMExponential.IsLift
  rw [hu,hv]
  exact F.conjugate σ he

end Colmez.ChosenBottom.Stage
