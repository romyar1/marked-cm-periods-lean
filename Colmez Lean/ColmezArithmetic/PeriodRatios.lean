import ColmezArithmetic.OppositeSymbol
import ColmezArithmetic.ActualBetti
import Colmez.AbsolutePeriod

/-!
# A single period comparison in both orders

This early sufficient condition ranges over all eigencharts. Paired
lattices alone allow unrelated changes of duality at different
embeddings, so this stronger condition is not justified by the
literature comparison. The coherent variant requires compatibility
of the dual pair for all lifts of each complex embedding.
-/
noncomputable section
open SharedLean.CM NumberField Module
open scoped Real Classical
namespace Colmez

/-- Unrestricted comparison equations in the two orders of the differentials in a
primitive chart. The field in which the embeddings split may be
larger than the CM field of the type. -/
def PeriodRatios (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {E : Type} [Field E] [NumberField E]
    [IsCMField E] (j : K →ₐ[ℚ] Qbar) {T : EmbeddingType E} (B : CMModel (ω.comp j) T),
    B.Eigenchart → ∀ b : B.Betti, b.IsRational → ∀ i : Fin B.n,
      ∃ x y, b.Symbol (periodOn P j) i x y ∧ b.OppositeSymbol i x y (periodOn P j)

namespace PeriodRatios
variable {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod} (h : PeriodRatios ω P)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {E : Type} [Field E]
    [NumberField E] [IsCMField E] {j : K →ₐ[ℚ] Qbar} {T : EmbeddingType E}
    (B : CMModel (ω.comp j) T) (he : B.Eigenchart)
include h he

theorem symbols : B.Symbols (periodOn P j) := by
  obtain ⟨b,hb⟩ := B.exists_rational_betti he
  intro i
  obtain ⟨x,y,hs,_⟩ := h j B he b hb i
  exact ⟨b,x,y,hs⟩

theorem normalized : P 1 = (Real.log (2 * π) : ℂ) := by
  obtain ⟨b,hb⟩ := B.exists_rational_betti he
  have hn : 0 < B.n := by
    have := finrank_pos (R := ℚ) (M := E)
    rw [← B.size] at this
    omega
  obtain ⟨x,y,hs,ho⟩ := h j B he b hb ⟨0,hn⟩
  exact b.normalize _ _ _ hs ho

end PeriodRatios
end Colmez
