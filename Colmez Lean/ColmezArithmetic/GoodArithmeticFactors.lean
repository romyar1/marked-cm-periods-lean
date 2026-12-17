import ColmezArithmetic.GoodFactor

/-!
# Local row estimates from the smooth factors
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
open Local.Good Local.Ordinary MvPowerSeries

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

omit [IsGalois ℚ K] in
/-- The smooth factor supplies all the ramified row conditions.
The ramification index, inertia degree, row counts and the
uniformizer spectrum are computed from the chosen place. -/
theorem rowParameters_of_factors
    (h : ∀ i, ∃ (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val]) (ζ : ℂ_[p.val]),
      s.FactorWithUniformizer M B p ι e P i D ζ) :
    s.RowParameters M B p ι e P := by
  apply s.rowParameters_of_canonical M B p ι e P
  intro i
  obtain ⟨D,ζ,H⟩ := h i
  obtain ⟨v,hv⟩ := s.rowChart_of_factor M B p ι e P i D ζ H
  exact ⟨D,v,s.rowUnit M B p ι e i ζ,ζ,hv⟩

omit [IsGalois ℚ K] in
/-- At good primes the prime-to-p and multiplication-by-p actions
suffice, with the canonical Frobenius rows. -/
theorem unramifiedParameters_of_factors
    (h : ∀ i, ∃ (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val]) (ζ : ℂ_[p.val]),
      s.SmoothFactor M B p ι e P i D ζ) :
    s.UnramifiedParameters M B p ι e P := by
  apply s.unramifiedParameters_of_canonical M B p ι e P
  intro i
  obtain ⟨D,ζ,H⟩ := h i
  exact s.unramifiedAxis_of_factor M B p ι e P i D ζ H
end Colmez.ChosenBottom.Stage
