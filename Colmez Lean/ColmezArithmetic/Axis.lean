import Lib.CM.Colmez.TypeLatticeIndex

/-!
# The two coordinate ideals in the comparison of component heights

This module uses Axiom Math's `New.Colmez.typeLattice` and their local
interpolation theorem from `Lib.CM.Colmez.TypeLatticeEigenline`. We allow
an arbitrary support for the Hodge submodule. We first compute the
projection of the supported lattice onto the marked coordinate, then
compare it with the intersection with the single axis. There is no
requirement that the different be tame or principal.
-/

noncomputable section
open Finset New.Colmez
namespace Colmez
variable {A O ι : Type*} [CommRing A] [CommRing O] [IsDedekindDomain O]
    [DecidableEq ι] {τ : ι → A →+* O}

/-- Projection onto `i` after imposing vanishing on the coordinates in `s`. -/
theorem projectionIdeal (hi : Function.Injective τ) (hm : IsLocallyMonogenic τ)
    (i : ι) (s : Finset ι) (his : i ∉ s) :
    eigenIdeal τ i s = ∏ j ∈ s, diffIdeal (τ i) (τ j) := by
  refine le_antisymm ?_ (prod_diffIdeal_le_eigenIdeal τ i s)
  intro y hy
  obtain ⟨x, hx, rfl, hz⟩ := mem_eigenIdeal.mp hy
  obtain ⟨t, b, hsum⟩ := exists_sum_of_mem_typeLattice τ hx
  have coord (j : ι) : x j = ∑ k : t, b k.val * τ j k.val := by
    rw [hsum, Finset.sum_apply, Finset.sum_coe_sort t (fun a => b a * τ j a)]
    exact sum_congr rfl fun _ _ => rfl
  have e := sum_mem_prod_diffIdeal (τ i) (fun j : s => τ j.val)
    (fun j h => his ((hi h).symm ▸ j.property))
    (fun j k h => Subtype.ext (hi h)) (hm i)
    (fun k : t => b k.val) (fun k : t => k.val)
    (fun j => by rw [← coord, hz j.val j.property])
  rw [← coord, prod_coe_sort s (fun j => diffIdeal (τ i) (τ j))] at e
  exact e

variable [Fintype ι]

/-- The full-axis ideal is the product of the projected Hodge ideal with
the differences *within* the type. This is the integral form of the
valuation correction of §2.1. -/
theorem axis_factorization (hi : Function.Injective τ) (hm : IsLocallyMonogenic τ)
    (S : Finset ι) (i : ι) (hiS : i ∈ S) :
    eigenIdeal τ i (univ.erase i) =
      eigenIdeal τ i (univ \ S) * ∏ j ∈ S.erase i, diffIdeal (τ i) (τ j) := by
  rw [projectionIdeal hi hm i _ (notMem_erase _ _),
    projectionIdeal hi hm i _ (by simp [hiS]), ← prod_union]
  · congr 1
    ext j
    by_cases hj : j = i
    · subst j
      simp [hiS]
    by_cases h : j ∈ S <;> simp [hj, h]
  · exact disjoint_left.mpr fun j hj hj' => (mem_sdiff.mp hj).2 (mem_erase.mp hj').2

/-- The correction at any finite prime, with its full multiplicity. -/
theorem axis_order (hi : Function.Injective τ) (hm : IsLocallyMonogenic τ)
    (S : Finset ι) (i : ι) (hiS : i ∈ S) {P : Ideal O} (hp : Prime P) :
    emultiplicity P (eigenIdeal τ i (univ.erase i)) =
      emultiplicity P (eigenIdeal τ i (univ \ S)) +
        ∑ j ∈ S.erase i, emultiplicity P (diffIdeal (τ i) (τ j)) := by
  rw [axis_factorization hi hm S i hiS, emultiplicity_mul hp, Finset.emultiplicity_prod hp]

end Colmez
