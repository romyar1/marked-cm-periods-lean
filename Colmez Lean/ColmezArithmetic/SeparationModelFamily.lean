import ColmezArithmetic.SeparationModelBuild
import ColmezArithmetic.SeparationExpansionFamily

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

set_option maxHeartbeats 1400000 in
theorem framed_of_division_fields (h₀ : C.PeriodChart B (Equiv.refl _) i s)
    (h₁ : C'.PeriodChart B (places E ρ).symm i t) (Z : C.Framed B ρ C' 1 one_ne_zero)
    (hZ : Z.Adjoint) (q : Z.D.Sections) (hq : Z.Reads q)
    (hd : ∀ N hN, Nonempty (Z.DivisionField N hN)) :
    C.FramedLaw B ρ C' i s t := by
  let W (N : ℕ) (hN : N ≠ 0) : C.Framed B ρ C' N hN :=
    if he : N = 1 then by subst N; exact Z else (Classical.choice (hd N hN)).build hZ
  have hw : W 1 one_ne_zero = Z := by simp [W]
  refine ⟨h₀,h₁,W,?_,fun N hN => ?_⟩
  · rw [hw]
    exact ⟨q,hq⟩
  · rw [hw]
    by_cases h : N = 1
    · subst N
      rw [hw]
      exact ⟨𝟙 _,Category.id_comp _,⟨𝟙 _,Category.comp_id _,by simp⟩,
        ⟨𝟙 _,Category.comp_id _,by simp⟩⟩
    · simp only [W,dite_eq_right h]
      exact Framed.DivisionField.extension _ hZ

end IntegralSection.Chart
end Colmez.Vacuum
