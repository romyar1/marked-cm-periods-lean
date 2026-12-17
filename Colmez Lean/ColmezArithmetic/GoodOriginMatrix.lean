import ColmezArithmetic.GoodSchemeAxes
import ColmezArithmetic.GoodTransportMatrix

/-!
# The scheme Jacobian is integral and invertible over the fraction field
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

open Local.Good Local.Ordinary New.Arakelov
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

/-- Tangent map on the scheme in the order of the Lie variables. -/
def originTransition : (I → B.L) ≃ₗ[B.L] (Fin B.n → B.L) :=
  (LinearEquiv.funCongrLeft B.L B.L (s.schemeAxes M B e)).symm.trans
    (chartChangeEquiv (B.C.integralOrigin p ι).w B.C.chart
      (B.C.integralOrigin p ι).chart (genDualBase_eq B.L))

def originJacobian : Matrix (Fin B.n) I ℂ_[p.val] :=
  transportMatrix (UniformSpace.Completion.coeRingHom.comp ι) (s.originTransition M B p ι e)

omit [IsGalois ℚ K] in
theorem originJacobian_apply (m : B.C.lattice) :
    s.originJacobian M B p ι e *ᵥ s.embeddedTangent M B p ι e m =
      B.C.originValue p ι (B.C.integralOrigin p ι) m :=
  transport_reorder (UniformSpace.Completion.coeRingHom.comp ι)
    (chartChangeEquiv (B.C.integralOrigin p ι).w B.C.chart
      (B.C.integralOrigin p ι).chart (genDualBase_eq B.L)) (s.schemeAxes M B e) m.val

omit [IsGalois ℚ K] in
theorem originJacobian_bound (t : Fin B.n) (i : I) : ‖s.originJacobian M B p ι e t i‖ ≤ 1 := by
  let m := s.primitiveVector M B e i
  have h := ((B.C.integralOrigin_lattice p ι) _).mp (Submodule.subset_span
    (Set.mem_range_self (f := B.C.originValue p ι (B.C.integralOrigin p ι)) m)) t
  rw [← s.originJacobian_apply M B p ι e m,show s.embeddedTangent M B p ι e m = Pi.single i 1 from
    s.embedded_primitive M B p ι e i,Matrix.mulVec_single_one] at h
  exact h

omit [IsGalois ℚ K] in
theorem originJacobian_inverse :
    ∃ J : Matrix I (Fin B.n) ℂ_[p.val],
      J * s.originJacobian M B p ι e = 1 ∧ s.originJacobian M B p ι e * J = 1 := by
  let φ : B.L →+* ℂ_[p.val] := UniformSpace.Completion.coeRingHom.comp ι
  let E := s.originTransition M B p ι e
  exact ⟨transportMatrix φ E.symm,transport_inverse φ E.symm,transport_inverse φ E⟩
end Colmez.ChosenBottom.Stage
