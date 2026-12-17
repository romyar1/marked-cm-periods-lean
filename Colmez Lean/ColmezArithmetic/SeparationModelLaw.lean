import ColmezArithmetic.SeparationModelFinite
import ColmezArithmetic.SeparationModelFamily

/-!
# The power family from the level-one geometric data

Only the complex division generators are compared for arbitrary N.
The field, abelian scheme, power line, permutation of its sections,
theta coordinates, rigidifications and section readings at higher
levels are all constructed from the [2] model.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (i : InfinitePlace E → Fin n) (s t : InfinitePlace E → ℂ)

def LevelOneLaw : Prop :=
  C.PeriodChart B (Equiv.refl _) i s ∧ C'.PeriodChart B (places E ρ).symm i t ∧
  C.MarkedDivision ρ C' ∧
  ∃ Z : C.Framed B ρ C' 1 one_ne_zero, Z.Adjoint ∧ ∃ q, Z.Reads q

set_option maxHeartbeats 1600000 in
theorem framed_of_level_one (h : C.LevelOneLaw B ρ C' i s t) :
    C.FramedLaw B ρ C' i s t := by
  obtain ⟨h₀,h₁,hm,Z,hZ,q,hq⟩ := h
  exact C.framed_of_division_fields B ρ C' i s t h₀ h₁ Z hZ q hq (Z.division_field hm)

end IntegralSection.Chart
end Colmez.Vacuum
