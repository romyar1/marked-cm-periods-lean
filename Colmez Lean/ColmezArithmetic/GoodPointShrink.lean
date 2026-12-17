import ColmezArithmetic.GoodPointChart

/-!
# Affine restriction of an étale coordinate neighbourhood of the zero point
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open PointFn

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A] {R T : Type}
    [CommRing R] [IsLocalRing R] {b : B ⟶ of R} {V U : A.left.Opens} {z : T → Γ(A.left,V)}

omit [AddObj A] in
/-- Restriction of the lifting property along an open immersion. -/
theorem etale_restrict (h : IsEtaleChart A.hom V z) (i : U ≤ V) :
    IsEtaleChart A.hom U (fun t => A.left.presheaf.map (homOfLE i).op (z t)) := by
  intro C D ψ hψ s x v hx hs he
  have hread {P : CommRingCat} {y : Spec P ⟶ A.left} (hy : LandsIn y U) (t : T) :=
    ofSection_map (z t) (homOfLE i).op hy
  obtain ⟨y,⟨hy,hz⟩,hu⟩ := h x v (hx.mono i) hs (funext fun t =>
    (congrFun he t).trans (hread hx t))
  have hy' : LandsIn y.left U := hψ.landsIn_of_comp (hy ▸ hx)
  refine ⟨y,⟨hy,funext fun t => (hread hy' t).trans (congrFun hz t)⟩,?_⟩
  rintro w ⟨hw,hwe⟩
  have hw' : LandsIn w.left U := hψ.landsIn_of_comp (hw ▸ hx)
  exact hu w ⟨hw,funext fun t => (hread hw' t).symm.trans (congrFun hwe t)⟩

theorem affine_neighbourhood (h : IsEtaleChart A.hom V z)
    (ho : LandsIn (0 : Over.mk (Spec.map b) ⟶ A).left V) :
    ∃ Q : Chart b A T, ∃ i : Q.W ≤ V,
      Q.z = fun t => A.left.presheaf.map (homOfLE i).op (z t) := by
  obtain ⟨U,hU,hmem,hinc⟩ := exists_isAffineOpen_mem_and_subset
    (x := (0 : Over.mk (Spec.map b) ⟶ A).left (IsLocalRing.closedPoint R))
    (U := V) (landsIn_iff_mem.mp ho)
  exact ⟨⟨U,_,hU,etale_restrict h hinc,landsIn_iff_mem.mpr hmem⟩,hinc,rfl⟩

end Colmez.Local.SeriesPoint
