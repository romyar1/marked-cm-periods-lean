import ColmezArithmetic.GoodArithmeticFactors
import ColmezArithmetic.GoodRowRank
import ColmezArithmetic.GoodRowEmbed
import ColmezArithmetic.GoodIdempotent
import ColmezArithmetic.GoodCotangent
import ColmezArithmetic.GoodOrbit

/-!
# From generators of the local cotangent modules to the row estimates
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
section

open Local.Good Local.Ordinary Local.SmoothChart MvPowerSeries Tate.FormalInverse

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val) (i : I)
    (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val]) (ζ : ℂ_[p.val])

/-- A system of smooth parameters on the projected factor.
The ambient tangent map has full column rank and the projected
cotangent module is spanned integrally. The projection is the
characteristic function of the actual Frobenius rows. -/
structure ProjectedFactor : Prop where
  origin : ∀ x, (D x).constantCoeff = 0
  tangent : ∃ L : Matrix I T ℂ_[p.val], L * jac P.u = 1
  generators : CotangentGenerators P (s.rowUnit M B p ι e i 1) D
  order : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)
  action : ∀ x, rescale (s.rowUnit M B p ι e i ζ) (D x) =
    C (rowAction (s.rowSize M B p ι e i) ζ x) * D x

omit [IsGalois ℚ K] [DecidableEq I] in
theorem rowUnit_projector :
    s.rowUnit M B p ι e i ζ * s.rowUnit M B p ι e i 1 = s.rowUnit M B p ι e i ζ := by
  funext q
  simp only [Pi.mul_apply,rowUnit]
  split <;> simp

omit [IsGalois ℚ K] in
theorem projection_of_factor (H : s.ProjectedFactor M B p ι e P i D ζ) :
    Projection P i D H.origin (s.rowUnit M B p ι e i 1) := by
  have hu (y : s.RowCoordinates M B p ι e i) :
      rowAction (s.rowSize M B p ι e i) ζ y ≠ 0 := by
    unfold rowAction
    exact pow_ne_zero _ (H.order.isUnit (s.unit_order_pos M B p ι e i).ne').ne_zero
  have hf (y : s.RowCoordinates M B p ι e i) :
      rescale (s.rowUnit M B p ι e i 1) (D y) = D y :=
    projection_eigenvector (s.rowUnit_projector M B p ι e i ζ)
      (hu y) (H.action y)
  refine ⟨?_,hf,H.generators.pullback H.origin (s.rowUnit_projector M B p ι e i 1) hf⟩
  exact (s.rowUnit_value M B p ι e i 1 (s.initialRow M B p ι e i) i (s.own_row M B p ι e i)).trans (one_pow _)

omit [IsGalois ℚ K] in
theorem smoothFactor_of_projection (ha : SmoothAddition P)
    (H : s.ProjectedFactor M B p ι e P i D ζ) : s.SmoothFactor M B p ι e P i D ζ := by
  obtain ⟨L,hL⟩ := H.tangent
  obtain ⟨κ,hκ,hκ₁⟩ := s.row_embedding M B p ι e i
  have hr := s.projection_of_factor M B p ι e P i D ζ H
  obtain ⟨J,hJ⟩ := jacobian_of_pullback (P := P) L hL hr.pullback κ hκ hκ₁
  exact ⟨split_of_right_inverse H.origin hJ,H.generators.smooth,hr.restricts,H.order,H.action,
    hr.preserves H.generators.smooth (SmoothAction.natural ha p.val)⟩

omit [IsGalois ℚ K] in
theorem factorWithUniformizer_of_projection (ha : SmoothAddition P)
    (H : s.ProjectedFactor M B p ι e P i D ζ)
    (z : 𝓞 s.L) (hz : z ∈ (s.localPlace M B p ι e i).asIdeal)
    (hz' : z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2)
    (hi : IteratedRows D (fun j => s.valueAt M B p ι (e j) z))
    (hv : SmoothAction P (fun j => s.valueAt M B p ι (e j) z)) :
    s.FactorWithUniformizer M B p ι e P i D ζ :=
  ⟨s.smoothFactor_of_projection M B p ι e P i D ζ ha H,z,hz,hz',hi,
    (s.projection_of_factor M B p ι e P i D ζ H).preserves H.generators.smooth hv⟩

end

open Local.Good Local.Ordinary MvPowerSeries Tate.FormalInverse

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

/-- At fixed primes, one generator for each Frobenius row.
Its uniformizer iterates span the projected cotangent space over
the valuation ring. Empty rows use the zero generator. -/
def CyclicParameters : Prop :=
  (∃ L : Matrix I T ℂ_[p.val], L * jac P.u = 1) ∧
  ∀ i, ∃ (z : 𝓞 s.L) (ζ : ℂ_[p.val])
      (W : Fin (s.rowHeight M B p ι e i) → MvPowerSeries I ℂ_[p.val]),
    z ∈ (s.localPlace M B p ι e i).asIdeal ∧ z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2 ∧
    SmoothAction P (fun j => s.valueAt M B p ι (e j) z) ∧
    IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1) ∧
    (∀ t, (W t).constantCoeff = 0) ∧
    (∀ t, rescale (s.rowUnit M B p ι e i ζ) (W t) = C (ζ ^ (p.val ^ t.val)) * W t) ∧
    CotangentGenerators P (s.rowUnit M B p ι e i 1)
      (orbitCoordinates (s.rowSize M B p ι e i) (fun j => s.valueAt M B p ι (e j) z) W)

omit [IsGalois ℚ K] in
theorem rowParameters_of_cyclic (ha : SmoothAddition P) (H : s.CyclicParameters M B p ι e P) :
    s.RowParameters M B p ι e P := by
  apply s.rowParameters_of_factors M B p ι e P
  intro i
  obtain ⟨z,ζ,W,hz,hz',hv,hζ,ho,hu,hc⟩ := H.2 i
  let d := s.rowSize M B p ι e i
  let v := fun j => s.valueAt M B p ι (e j) z
  exact ⟨orbitCoordinates d v W,ζ,s.factorWithUniformizer_of_projection M B p ι e P i _ ζ ha
    ⟨orbit_origin d ho,H.1,hc,hζ,orbit_action d hu⟩ z hz hz' (orbit_iterates d) hv⟩

omit [IsGalois ℚ K] in
/-- For an unramified prime, the Teichmüller eigenparameters and
cotangent generation suffice. -/
theorem unramifiedParameters_of_projection (ha : SmoothAddition P)
    (H : ∀ i, ∃ (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val])
      (ζ : ℂ_[p.val]), s.ProjectedFactor M B p ι e P i D ζ) :
    s.UnramifiedParameters M B p ι e P := by
  apply s.unramifiedParameters_of_factors M B p ι e P
  intro i
  obtain ⟨D,ζ,hD⟩ := H i
  exact ⟨D,ζ,s.smoothFactor_of_projection M B p ι e P i D ζ ha hD⟩
end Colmez.ChosenBottom.Stage
