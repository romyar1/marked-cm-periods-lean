import ColmezArithmetic.GoodInvariantFields
import ColmezArithmetic.GoodOriginMatrix

/-!
# The formal group exponential supplies the entire smooth tangent comparison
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

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

/-- The expansion in the selected scheme chart, with the prescribed
differential and integral addition. -/
structure SchemeExponential where
  u : Fin B.n → MvPowerSeries I ℂ_[p.val]
  zero : ∀ t, (u t).constantCoeff = 0
  tangent : jac u = s.originJacobian M B p ι e
  addition : ∀ t, pull 1 1 0 (u t) ∈ functions (triple u) (triple_zero zero)

namespace SchemeExponential
variable {s M B p ι e} (D : s.SchemeExponential M B p ι e)

def parameters : Parameters I (Fin B.n) p.val where
  u := D.u
  zero := D.zero
  invariant := invariant_of_addition (hu := D.zero) (by
    rw [D.tangent]
    exact s.originJacobian_bound M B p ι e) D.addition

omit [IsGalois ℚ K] in
theorem smooth : SmoothAddition D.parameters := D.addition

omit [IsGalois ℚ K] in
theorem chart : s.SchemeChart M B p ι e D.parameters := by
  refine ⟨D.u,D.zero,rfl,fun m => ?_⟩
  rw [D.tangent,s.originJacobian_apply]

omit [IsGalois ℚ K] in
theorem inverse :
    ∃ J : Matrix I (Fin B.n) ℂ_[p.val],
      J * jac D.u = 1 ∧ jac D.u * J = 1 := by
  rw [D.tangent]
  exact s.originJacobian_inverse M B p ι e

omit [IsGalois ℚ K] in
theorem actions (ha : ∀ t, SmoothAction D.parameters
    (s.integerAction M B p ι e (RingOfIntegers.basis s.L t))) :
    s.BasisActions M B p ι e D.parameters :=
  ⟨D.inverse,ha⟩

end SchemeExponential
end Colmez.ChosenBottom.Stage
