import ColmezArithmetic.TerminalHalf

/-!
# The splitting given by the norm generator

The marked and weight halves can intersect in any number of places.
-/

noncomputable section
open New New.Space NumberField Valued
open scoped Classical
namespace Colmez.Terminal
open RankScalar
variable {E : Type} [Field E] [CMType E] {N : ℕ} [hp : Fact N.Prime] {z : 𝓞 E}

theorem factor_split (hs : SplitsCompletely E N) (hz : z * star z = N) :
    IsSplitLevel (places N z) N where
  star_notMem _ hw h := star_away hp.out hs hz hw ((places_iff hp.out hz).mp h)
  q_eq _ hw := hs.q_eq ((mem_finPlacesAbove_iff hp.out).mp (Finset.mem_filter.mp hw).1)
  v_natCast _ hw := by
    have h := (mem_finPlacesAbove_iff hp.out).mp (Finset.mem_filter.mp hw).1
    simpa [← v_algebraMap_eq_intValuation] using hs.intValuation_natCast h
  natCast_mem_iff w := by
    rw [places_iff hp.out hz,places_iff hp.out hz,mem_star_place,← hz]
    constructor
    · exact Ideal.IsPrime.mem_or_mem inferInstance
    · rintro (h|h)
      · exact w.asIdeal.mul_mem_right _ h
      · exact w.asIdeal.mul_mem_left _ h

end Colmez.Terminal
