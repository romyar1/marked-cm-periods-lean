import ColmezArithmetic.GoodChartBaseChange
import ColmezArithmetic.GoodSizeBound
import ColmezArithmetic.GoodJacobianData

/-!
# Recovering the Jacobian comparison from the integral tangent basis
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
open Local.Good Local.Ordinary Tate.FormalInverse
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

/-- The Jacobian of the smooth parameters takes the given global
Lie lattice, after extension of scalars, onto the unit coordinate
lattice. This only concerns norms and linear combinations of vectors. -/
def TangentChart : Prop :=
  CoordinateLattice (fun m => jac P.u *ᵥ s.embeddedTangent M B p ι e m)

variable [DecidableEq I] [DecidableEq T]

omit [IsGalois ℚ K] in
theorem integralJacobian_of_tangentChart (hb : s.BasisActions M B p ι e P)
    (h : s.TangentChart M B p ι e P) : s.IntegralJacobian M B p ι e P := by
  obtain ⟨V,hV,_⟩ := hb.1
  have hd : Fintype.card (Fin B.n) ≤ Fintype.card T := by
    rw [Fintype.card_fin]
    exact size_bound e B.size hV
  refine jacobianComparison_of_lattice p ι B.C.lattice B.C.fg
    (x := s.embeddedTangent M B p ι e) hd ?_ ?_ h
  · intro v w
    funext i
    change (ι (v.val (s.index M B (e i)) + w.val (s.index M B (e i))) : ℂ_[p.val]) =
      (ι (v.val (s.index M B (e i))) : ℂ_[p.val]) + ι (w.val (s.index M B (e i)))
    rw [map_add,UniformSpace.Completion.coe_add]
  · intro b v
    funext i
    change (ι (b.val * v.val (s.index M B (e i))) : ℂ_[p.val]) =
      (ι b.val : ℂ_[p.val]) * ι (v.val (s.index M B (e i)))
    rw [map_mul,UniformSpace.Completion.coe_mul]
end Colmez.ChosenBottom.Stage
