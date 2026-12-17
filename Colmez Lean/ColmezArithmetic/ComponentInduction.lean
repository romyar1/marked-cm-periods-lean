import ColmezArithmetic.StageTangent
import ColmezArithmetic.PeriodRatios

/-!
# The geometric comparison required by the auxiliary towers

This condition compares two individual Chern degrees after induction.
It does not assert any relation among unrelated CM types, or the
existence of a period functional.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)}

def MarkedSplitting.Transfers (M : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp M.ι) (F.induce S)) (A : CMModel (ω.comp j) S) : Prop :=
  ∀ {i : Fin B.n} {k : Fin A.n}, (B.τ i).comp F.incl = M.incl.comp (A.τ k) →
    2 * B.C.part B.D i = 2 * A.C.part A.D k + Real.log (rootDiscr F.L / rootDiscr E)

def ComponentInduction (ω : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp M.ι) (F.induce S)) (A : CMModel (ω.comp j) S),
    B.Eigenchart → A.Eigenchart → M.Transfers B A

theorem PeriodRatios.induction {P : AbsolutePeriod} (hp : PeriodRatios ω P) :
    ComponentInduction ω := by
  intro E K _ _ _ _ _ _ j S τ F M B A hb ha i k h
  exact M.height_above B A (hp.symbols _ ha) (hp.symbols _ hb) h

end Colmez
