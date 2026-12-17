import ColmezArithmetic.GoodFrobeniusCoefficients
import ColmezArithmetic.GoodIntegerData
import ColmezArithmetic.GoodOrbitMatrix

/-!
# From a cyclic CM cotangent lattice to the actual fixed-prime span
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

variable {I T : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)

omit [IsGalois ℚ K] in
theorem integerAction_row {z : 𝓞 s.L}
    (hz : z ∈ (s.localPlace M B p ι e i).asIdeal)
    (hz' : z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2)
    (n : ℕ) (b : 𝓞 s.L) :
    ∃ c : Fin (s.rowSize M B p ι e i n) → valRingCp p.val,
      ∀ q ∈ s.frobeniusRow M B p ι e i n,
        s.integerAction M B p ι e b q = ∑ k, (c k : ℂ_[p.val]) *
          s.integerAction M B p ι e z q ^ k.val := by
  exact frobenius_coefficients p (s.restricted M B p ι) (s.label M (e i))
    (fun q => s.label M (e q)) (s.frobeniusRow M B p ι e i n) n
    (fun _ h => s.frobeniusRow_place M B p ι e i h)
    (fun _ h => (mem_filter.mp h).2) hz hz' b

variable [DecidableEq I] [Fintype T] (P : Parameters I T p.val)

omit [IsGalois ℚ K] in
theorem ramifiedSpans_of_cyclic
    (H : CyclicDifferential (jac P.u) (s.integerAction M B p ι e)) :
    s.RamifiedSpans M B p ι e P := by
  intro j
  obtain ⟨z,hz,hz'⟩ := s.exists_row_uniformizer M B p ι e j
  obtain ⟨ζ,hζ⟩ := s.exists_row_root M B p ι e j
  let R := fun t : Fin (s.rowHeight M B p ι e j) => s.frobeniusRow M B p ι e j t.val
  have hf (q : I) :
      (s.rowUnit M B p ι e j 1 q = 0 ∧ s.rowUnit M B p ι e j ζ q = 0) ∨
      ∃ t, q ∈ R t ∧ s.rowUnit M B p ι e j 1 q = 1 ∧
        s.rowUnit M B p ι e j ζ q = ζ ^ (p.val ^ t.val) := by
    by_cases h : ∃ t, q ∈ R t
    · obtain ⟨t,ht⟩ := h
      exact Or.inr ⟨t,ht,(s.rowUnit_value M B p ι e j 1 t q ht).trans (one_pow _),
        s.rowUnit_value M B p ι e j ζ t q ht⟩
    left
    exact ⟨dite_eq_right h,dite_eq_right h⟩
  obtain ⟨W,L,hL⟩ := H.matrix (d := s.rowSize M B p ι e j)
    (v := s.integerAction M B p ι e z) hζ (s.rowHeight_pos M B p ι e j) R hf
    (fun t => s.integerAction_row M B p ι e j hz hz' t.val)
  exact ⟨z,ζ,W,L,hz,hz',hζ,hL⟩
end Colmez.ChosenBottom.Stage
