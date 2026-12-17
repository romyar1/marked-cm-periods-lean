import ColmezArithmetic.SeparationSeedLaw
import ColmezArithmetic.SeparationSeedLefschetz
import ColmezArithmetic.SeparationSeedCoordinate

/-!
# A normalized analytic frame on the original line

The two signed readings determine both multipliers. Linear systems
on the doubled pullbacks and the theta coordinates in those
systems are consequences of the original geometric data.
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

def AnalyticLaw : Prop :=
  C.PeriodChart B (Equiv.refl _) i s ∧ C'.PeriodChart B (places E ρ).symm i t ∧
  C.MarkedDivision ρ C' ∧
  ∃ (j : H.I) (_ : C.Local j) (_ : C'.Local j) (R : (C.marker B).Extension)
      (_ : ModuleObj (𝓞 E) R.A) (P : R.Uniform R.β C)
      (Q : R.Uniform ((ρ : ℂ →+* ℂ).comp R.β) C'),
    R.polarization.ParallelogramLaw ∧ R.Adjoint ∧ P.Action ∧ Q.Action

set_option maxHeartbeats 1500000 in
theorem theta_of_analytic (h : C.AnalyticLaw B ρ C' i s t) (hc : C.Signed) (hc' : C'.Signed) :
    C.DoubledThetaLaw B ρ C' i s t := by
  obtain ⟨h₀,h₁,hm,j,D,D',R,ha,P,Q,hp,hr,hP,hQ⟩ := h
  obtain ⟨X,hX⟩ := P.theta hP (P.generated hp hc) D hc
  obtain ⟨Y,hY⟩ := Q.theta hQ (Q.generated hp hc') D' hc'
  exact ⟨h₀,h₁,hm,R,ha,j,X,Y,hp,hr,hX,hY⟩

end Colmez.Vacuum.IntegralSection.Chart
