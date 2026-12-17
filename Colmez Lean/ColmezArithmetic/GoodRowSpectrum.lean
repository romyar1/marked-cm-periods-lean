import ColmezArithmetic.GoodRowUniformizer
import ColmezArithmetic.GoodCanonicalRows
import ColmezArithmetic.GoodWildLabels

/-!
# The actual uniformizer spectrum on the rows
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

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)
    (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val])

omit [IsGalois ℚ K] in
/-- The spectrum of the actual uniformizer on each residue row.
The row cardinality and the norm on all its eigenvalues come from
the finite embedding. -/
theorem localSpectrum {ζ : ℂ_[p.val]} {u : I → ℂ_[p.val]} (z : 𝓞 s.L)
    (hz : z ∈ (s.localPlace M B p ι e i).asIdeal)
    (hz' : z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2)
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1))
    (hU : ∀ x, rescale u (D x) = C (rowAction (s.rowSize M B p ι e i) ζ x) * D x)
    (hIn : ∀ x j, coeff (Finsupp.single j 1) (D x) ≠ 0 →
      ∃ t : Fin (s.rowHeight M B p ι e i), j ∈ s.frobeniusRow M B p ι e i t.val)
    (hu : ∀ t : Fin (s.rowHeight M B p ι e i), ∀ j ∈ s.frobeniusRow M B p ι e i t.val,
      u j = ζ ^ (p.val ^ t.val))
    (t : Fin (s.rowHeight M B p ι e i)) (ht : 0 < s.rowSize M B p ι e i t) :
    ∃ α : Fin (s.rowSize M B p ι e i t) → ℂ_[p.val],
      (∀ j, ‖α j‖ = ‖s.valueAt M B p ι (e i) z‖) ∧
      Spectrum D (fun j => s.valueAt M B p ι (e j) z) t ht α :=
  spectrum_of_labels (fun q => s.frobeniusRow M B p ι e i q.val) (fun _ => rfl)
    hζ hU hIn hu (fun _ _ hj => (s.row_uniformizer_norm M B p ι e i z hz hz' hj).trans
      (s.row_uniformizer_norm M B p ι e i z hz hz' (s.own_row M B p ι e i)).symm) t ht

omit [IsGalois ℚ K] [Fintype I] in
theorem exists_row_uniformizer :
    ∃ z : 𝓞 s.L, z ∈ (s.localPlace M B p ι e i).asIdeal ∧
      z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2 := by
  let w := s.localPlace M B p ι e i
  have hlt : w.asIdeal ^ 2 < w.asIdeal := by
    rw [pow_two]
    refine lt_of_le_of_ne Ideal.mul_le_left (fun he => ?_)
    exact w.isPrime.ne_top (mul_left_cancel₀ w.ne_bot (he.trans (Ideal.mul_top _).symm))
  exact IsConcreteLE.exists_of_lt hlt
end Colmez.ChosenBottom.Stage
