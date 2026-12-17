import ColmezArithmetic.RankFillingResidue
import New.Spanning.Unfolding.ReducedGroups

/-!
# Surjectivity of reduction in an arbitrary filling

Lift the prescribed matrices in the standard integral group. Pair
the resulting integral matrix with its inverse adjoint for the
filling Gram matrix. Gluing them on the chosen places and their
conjugates gives an element of the filling lattice stabilizer.
-/

noncomputable section
open New New.Filling NumberField Matrix
open scoped Classical

namespace Colmez.RankFilling

private theorem inverse_adjoint {R ι : Type} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] (u : GL ι R) {J : Matrix ι ι R} (hJ : IsUnit J) :
    ∃ u' : Matrix ι ι R, u.valᴴ * J * u' = J := by
  obtain ⟨K,hK⟩ := hJ.exists_right_inv
  refine ⟨K * u⁻¹.valᴴ * J,?_⟩
  rw [← mul_assoc, ← mul_assoc, mul_assoc u.valᴴ J, hK, mul_one,
    ← conjTranspose_mul, u.inv_mul, conjTranspose_one, one_mul]

theorem reduction_surjective {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (S : Filling E 𝔰) : Function.Surjective S.reduction := by
  intro t
  have : IsConjApart (place S) := by
    refine ⟨S.chosenPlaces_injective, fun i j hij ↦ ?_⟩
    exact S.star_notMem_chosenPlaces i.2.prop (show star (place S i) ∈ S.chosenPlaces j.1 by
      rw [hij]; exact j.2.prop)
  obtain ⟨k,-,hk⟩ := exists_reduceFamily_eq (w := place S) (fun p ↦ t p.1 p.2)
  let u : GL 𝔰.BesselIndex (Ô E) := stdLevel.map 𝔰.BesselIndex (RingHom.id (Ô E)) k
  have hJ : IsUnit (S.latticeMiddle (Ô E)).splitGram := Floors.IsHermitianUnit.isUnit
  obtain ⟨u',hu'⟩ := inverse_adjoint u hJ
  obtain ⟨g,-,hg⟩ := S.exists_reduction_eq_of_invAdjoint Set.univ hu'
  refine ⟨g, funext₂ fun i w ↦ Units.ext ?_⟩
  rw [hg ⟨i,w⟩, ite_eq_left (Set.mem_univ _)]
  exact congrArg Units.val (congrFun hk ⟨i,w⟩)

end Colmez.RankFilling
