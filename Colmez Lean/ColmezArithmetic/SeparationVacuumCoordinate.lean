import ColmezArithmetic.SeparationVacuumFlat

/-!
# A section with nonzero constant term

Flat base change supplies a section with nonzero theta reading
at the origin. Its ordinary expansion then has nonzero constant term.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    {s t : InfinitePlace E → ℂ} {F G : Series E}

theorem ReadingAt.nonvanishing (X : C.ReadingAt ρ C' s t F G 1)
    : ∃ p : X.D.Sections, (X.germ p).constantCoeff ≠ 0 := by
  obtain ⟨p,hp⟩ := X.b.nonzero_reading 0
  refine ⟨p,fun he => hp ?_⟩
  have ht := congrArg PowerSeries.constantCoeff (X.expansion p 0)
  rw [arcTaylor,constantCoeff_taylorAtZero] at ht
  have hl {I : Type} [Fintype I] (v : I → ℂ) (P : MvPowerSeries I ℂ) :
      PowerSeries.constantCoeff (line v P) = P.constantCoeff := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.rename (fun _ : I => ())
      (MvPowerSeries.rescale v P)) = _
    rw [MvPowerSeries.constantCoeff_rename,rescale_constant]
  rw [hl,map_mul,MvPowerSeries.constantCoeff_map,he,map_zero,zero_mul] at ht
  simpa only [Pi.zero_apply,zero_mul,mul_zero] using! ht

end IntegralSection.Chart
end Colmez.Vacuum
