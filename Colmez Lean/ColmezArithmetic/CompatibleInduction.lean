import ColmezArithmetic.ComponentInduction
import ColmezArithmetic.RectCoherent

/-!
# Induction with compatible duality over every complex embedding

The distinguished embeddings recover the two specified splittings.
Both charts retain conjugates of their initial duality at all lifts
of every embedding. This rules out an independent change of the dual
Betti coordinates at a single place.
-/
noncomputable section
open NumberField SharedLean.CM
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}

def CMModel.Compatible (B : CMModel η S) : Prop :=
  B.Eigenchart ∧ ∃ σ : B.L →+* ℂ, (∀ x, σ (B.φ x) = η x) ∧ B.Coherent σ

def CompatibleInduction (ω : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp M.ι) (F.induce S)) (A : CMModel (ω.comp j) S),
    B.Compatible → A.Compatible → M.Transfers B A

end Colmez
