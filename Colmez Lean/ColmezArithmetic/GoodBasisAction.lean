import ColmezArithmetic.GoodTeichAction
import ColmezArithmetic.GoodDiagonalBasis

/-!
# The CM action from a finite family of smooth endomorphisms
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
open Local.Good Local.Ordinary MvPowerSeries Tate.FormalInverse

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (e : I ≃ InfinitePlace s.L) (P : Parameters I T p.val)

/-- It suffices to certify the finitely many actions in one
integral basis of the CM integers. -/
def BasisActions : Prop :=
  (∃ J : Matrix I T ℂ_[p.val], J * jac P.u = 1 ∧ jac P.u * J = 1) ∧
  ∀ t, SmoothAction P (s.integerAction M B p ι e (RingOfIntegers.basis s.L t))

omit [IsGalois ℚ K] in
theorem integerActions_of_basis (ha : SmoothAddition P) (H : s.BasisActions M B p ι e P) :
    s.IntegerActions M B p ι e P := by
  obtain ⟨J,hj,hj'⟩ := H.1
  refine ⟨H.1,smooth_diagonal_basis (RingOfIntegers.basis s.L) (fun q => integralAt p
    ((s.restricted M B p ι).comp (s.label M (e q)).toRingHom)) ?_ ha hj hj' H.2⟩
  intro z q
  rfl
end Colmez.ChosenBottom.Stage
