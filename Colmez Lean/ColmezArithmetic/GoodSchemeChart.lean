import ColmezArithmetic.GoodFormalTransition
import ColmezArithmetic.GoodOriginChart
import ColmezArithmetic.GoodTangentData

/-!
# Recovering the tangent lattice from the formal pullback of a local chart
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Ordinary Local.SmoothChart Tate.FormalInverse MvPowerSeries
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

/-- The local chart of the model pulls back to a second presentation
of the same smooth function ring. The differential in generic Lie
coordinates is the change of coordinates on the scheme at zero. -/
def SchemeChart : Prop :=
  ∃ (Q : Fin B.n → MvPowerSeries I ℂ_[p.val]) (hq : ∀ i, (Q i).constantCoeff = 0),
    P.base.ring = functions Q hq ∧
    ∀ m : B.C.lattice, jac Q *ᵥ s.embeddedTangent M B p ι e m =
      B.C.originValue p ι (B.C.integralOrigin p ι) m

omit [IsGalois ℚ K] in
theorem tangentChart_of_scheme [DecidableEq I] [DecidableEq T]
    (hb : s.BasisActions M B p ι e P) (h : s.SchemeChart M B p ι e P) :
    s.TangentChart M B p ι e P := by
  obtain ⟨Q,hq,hr,he⟩ := h
  obtain ⟨J,_,hJ⟩ := hb.1
  apply coordinateLattice_of_transition (x := s.embeddedTangent M B p ι e) hJ hq hr
  simp only [he]
  exact B.C.integralOrigin_lattice p ι
end Colmez.ChosenBottom.Stage
