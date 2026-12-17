import ColmezArithmetic.GoodTeichPower
import ColmezArithmetic.GoodLinearRows

/-!
# Local factors from integral tangent matrices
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
    (e : I ≃ InfinitePlace s.L) (P : Parameters I T p.val) (i : I) (v : I → ℂ_[p.val])
    (ζ : ℂ_[p.val]) (W : Matrix (Fin (s.rowHeight M B p ι e i)) T (valRingCp p.val))

/-- The input on a single local factor is a pair of smooth endomorphisms
and a finite matrix equality. W chooses an integral linear combination
of the original parameters for each row. L witnesses generation of the
projected cotangent lattice by the indicated iterates. -/
structure MatrixRows : Prop where
  tangent : ∃ J : Matrix I T ℂ_[p.val], J * jac P.u = 1 ∧ jac P.u * J = 1
  order : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)
  unit : SmoothAction P (s.rowUnit M B p ι e i ζ)
  multiplication : SmoothAction P v
  span : ∃ L : Matrix T (s.RowCoordinates M B p ι e i) (valRingCp p.val),
    jac P.u * Matrix.diagonal (s.rowUnit M B p ι e i 1) =
      L.map (valRingCp p.val).subtype * cyclicTangent (s.rowSize M B p ι e i)
        (s.rowUnit M B p ι e i ζ) v ζ (W.map (valRingCp p.val).subtype * jac P.u)

def rowGenerators := averagedRows P (p.val ^ s.rowHeight M B p ι e i - 1)
  (s.rowUnit M B p ι e i ζ) ζ W

omit [IsGalois ℚ K] in
theorem projectedFactor_of_matrices (H : s.MatrixRows M B p ι e P i v ζ W) :
    s.ProjectedFactor M B p ι e P i
      (orbitCoordinates (s.rowSize M B p ι e i) v (s.rowGenerators M B p ι e P i ζ W)) ζ := by
  obtain ⟨J,hJ,hJ'⟩ := H.tangent
  obtain ⟨L,hL⟩ := H.span
  have hm := s.unit_order_pos M B p ι e i
  have hu := s.rowUnit_period M B p ι e i H.order
  have hr := s.smooth_row_projector M B p ι e i H.order H.unit
  have he := H.order.pow_eq_one
  have hw := averagedRows_smooth (W := W) hm (s.row_order_coprime M B p ι e i) he H.unit
  unfold rowGenerators
  refine ⟨orbit_origin _ averagedRows_origin,⟨J,hJ⟩,?_,H.order,
    orbit_action _ (averagedRows_action hm hu he)⟩
  refine generators_of_orbit J hJ' hr H.multiplication averagedRows_origin hw _ L ?_
  rw [jac_rescale,averagedRows_jac _ hm hu he]
  exact hL

omit [IsGalois ℚ K] in
/-- The ramified estimate from the original smooth actions and
linear algebra on the cotangent lattice. -/
theorem rowParameters_of_matrices (ha : SmoothAddition P)
    (H : ∀ i, ∃ (z : 𝓞 s.L) (ζ : ℂ_[p.val])
        (W : Matrix (Fin (s.rowHeight M B p ι e i)) T (valRingCp p.val)),
      z ∈ (s.localPlace M B p ι e i).asIdeal ∧ z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2 ∧
      s.MatrixRows M B p ι e P i (fun j => s.valueAt M B p ι (e j) z) ζ W) :
    s.RowParameters M B p ι e P := by
  apply s.rowParameters_of_factors M B p ι e P
  intro k
  obtain ⟨z,ξ,A,hz,hz',h⟩ := H k
  have hp := s.projectedFactor_of_matrices M B p ι e P k _ ξ A h
  exact ⟨_,ξ,s.factorWithUniformizer_of_projection M B p ι e P k _ ξ ha hp z hz hz'
    (orbit_iterates _) h.multiplication⟩

omit [IsGalois ℚ K] in
/-- At an unramified prime use the identity for the second action.
The rows have length at most one. -/
theorem unramifiedParameters_of_matrices (ha : SmoothAddition P)
    (H : ∀ i, ∃ (ζ : ℂ_[p.val]) (W : Matrix (Fin (s.rowHeight M B p ι e i)) T (valRingCp p.val)),
      s.MatrixRows M B p ι e P i 1 ζ W) :
    s.UnramifiedParameters M B p ι e P := by
  apply s.unramifiedParameters_of_projection M B p ι e P ha
  intro k
  obtain ⟨ξ,A,h⟩ := H k
  exact ⟨_,ξ,s.projectedFactor_of_matrices M B p ι e P k 1 ξ A h⟩
end Colmez.ChosenBottom.Stage
