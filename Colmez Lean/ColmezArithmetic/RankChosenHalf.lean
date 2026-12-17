import ColmezArithmetic.RankGenerator
import Lib.Adelic.Unitary.CongruenceLevels

/-!
# The half of a split prime selected by a norm equation

A factor of a squarefree norm chooses exactly one place in each
conjugate pair. Reduction of an integral adele and its conjugate on
that half detects divisibility by the rational prime.
-/

noncomputable section
open New NumberField Ideal Valued
open scoped Classical

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {p c : ℕ} {z : 𝓞 E}

def half (p : ℕ) (z : 𝓞 E) : Set (FinPlace E) :=
  {w | z ∈ w.asIdeal ∧ (p : 𝓞 E) ∈ w.asIdeal}

theorem half_equiv (hp : p.Prime) (hs : SplitsCompletely E p)
    (hz : z * star z = (p : 𝓞 E) * c) (hc : p.Coprime c) :
    Nonempty (InfinitePlace E ≃ half p z) :=
  hs.nonempty_infinitePlace_equiv_finPlace hp hz hc

theorem half_away (hs : SplitsCompletely E p)
    (hz : z * star z = (p : 𝓞 E) * c) (hc : p.Coprime c)
    {w : FinPlace E} (hw : w ∈ half p z) : z ∉ (star w).asIdeal := by
  rw [mem_star_place, hs.star_mem_iff_notMem hw.2 hz hc, not_not]
  exact hw.1

theorem half_dvd (hs : SplitsCompletely E p)
    (hz : z * star z = (p : 𝓞 E) * c) (hc : p.Coprime c) (r : Ô E) :
    (p : Ô E) ∣ r ↔ ∀ w : half p z, reduceAt w.val r = 0 ∧ reduceAt w.val (star r) = 0 := by
  have hmem (w : FinPlace E) : (p : 𝓞 E) ∈ (star w).asIdeal ↔ (p : 𝓞 E) ∈ w.asIdeal := by
    rw [mem_star_place, star_natCast]
  have he (w : FinPlace E) : reduceAt w (star r) = 0 ↔ reduceAt (star w) r = 0 := by
    simp [reduceAt_eq_zero]
  have h : (p : Ô E) ∣ r ↔ ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → reduceAt w r = 0 := by
    simpa using dvd_iff_reduceAt_eq_zero hs.intValuation_natCast r
  refine h.trans ⟨fun hr w ↦ ⟨hr w w.prop.2, (he _).mpr (hr _ ((hmem w).mpr w.prop.2))⟩,
    fun hr w hw ↦ ?_⟩
  by_cases ha : z ∈ w.asIdeal
  · exact (hr ⟨w,ha,hw⟩).1
  · have ha' := mem_star_place.mpr ((hs.star_mem_iff_notMem hw hz hc).mpr ha)
    exact (congrArg (fun u : FinPlace E ↦ reduceAt u r = 0) (star_star w)).mp <| (he (star w)).mp (hr ⟨star w,ha',(hmem w).mpr hw⟩).2

end Colmez.RankFilling
