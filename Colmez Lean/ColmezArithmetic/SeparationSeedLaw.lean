import ColmezArithmetic.SeparationSeedBuild

/-!
# A section law with the marked Hodge variety fixed

There is no auxiliary choice of an abelian variety, a section,
or a division point. The analytic input is a pair of theta charts
for the doubled line of the specified Hodge variety.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    {H : IntegralSection B.A} {σ : L →+* ℂ} (C : H.Chart σ E)
    (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)] (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (i : InfinitePlace E → Fin n) (s t : InfinitePlace E → ℂ)

def DoubledThetaLaw : Prop :=
  C.PeriodChart B (Equiv.refl _) i s ∧ C'.PeriodChart B (places E ρ).symm i t ∧
  C.MarkedDivision ρ C' ∧
  ∃ (R : (C.marker B).Extension) (_ : ModuleObj (𝓞 E) R.A) (j : H.I)
      (P : R.Theta R.β C j) (Q : R.Theta ((ρ : ℂ →+* ℂ).comp R.β) C' j),
    R.polarization.ParallelogramLaw ∧ R.Adjoint ∧ P.Action ∧ Q.Action

set_option maxHeartbeats 1300000 in
theorem level_one_of_theta (h : C.DoubledThetaLaw B ρ C' i s t) :
    C.LevelOneLaw B ρ C' i s t := by
  obtain ⟨h₀,h₁,hm,R,ha,j,P,Q,hp,hr,hP,hQ⟩ := h
  exact ⟨h₀,h₁,hm,Marker.Extension.framed_pair P Q hp hr hP hQ hm⟩

end Colmez.Vacuum.IntegralSection.Chart
