import ColmezArithmetic.SeparationIntegralExponential

/-!
# The two analytic charts from a single integral CM action

The field of the marked point suffices. Its two embeddings lift
the given complex uniformizations and transport the adjoint law.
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

set_option maxHeartbeats 1500000 in
theorem analytic_of_integral [ModuleObj (𝓞 E) B.A]
    (hs : H.bundle.picClass.ParallelogramLaw) (ha : H.Adjoint E)
    (h₀ : C.PeriodChart B (Equiv.refl _) i s) (h₁ : C'.PeriodChart B (places E ρ).symm i t)
    (hm : C.MarkedDivision ρ C') (j : H.I) (D : C.Local j) (D' : C'.Local j)
    (hc : C.Covers) (hc' : C'.Covers) (hA : C.Equivariant) (hA' : C'.Equivariant) :
    C.AnalyticLaw B ρ C' i s t := by
  let R := (C.marker B).trivial
  have he : R.β.comp R.κ = σ := (C.marker B).restricts
  have he' : ((ρ : ℂ →+* ℂ).comp R.β).comp R.κ = (ρ : ℂ →+* ℂ).comp σ :=
    congrArg (RingHom.comp (ρ : ℂ →+* ℂ)) he
  let P := R.uniformOf R.β C he hc
  let Q := R.uniformOf ((ρ : ℂ →+* ℂ).comp R.β) C' he' hc'
  exact ⟨h₀,h₁,hm,j,D,D',R,inferInstance,P,Q,Marker.Extension.symmetric_of hs,
    Marker.Extension.adjoint_of ha,P.action_of hA,Q.action_of hA'⟩

end Colmez.Vacuum.IntegralSection.Chart
