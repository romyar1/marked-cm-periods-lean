import ColmezArithmetic.GoodReadingTransport
import ColmezArithmetic.GoodReadingRegular

/-!
# Restriction to each factor and transport of the product formal point
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint Ordinary SmoothChart
open scoped MonoidalCategory

variable {I T : Type} [Fintype I] [Fintype T] {B : CommRingCat} {A : Over (Spec B)}
    {b : B ⟶ of ℂ} {p : ℕ} [Fact p.Prime] {d : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

theorem toComplex_inBlock (k : Fin 3) :
    (toComplex ξ (triple_zero hu)).comp (inBlock (valRingCp p) T k) =
    (inBlock ℂ I k).comp (toComplex ξ hu) := by
  apply RingHom.ext
  intro F
  simp only [toComplex,RingHom.comp_apply]
  rw [expand_inBlock hu k F,map_inBlock]

private theorem spec_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U]
    (f : R →+* S) (g : S →+* U) :
    specMap g ≫ specMap f = specMap (g.comp f) :=
  (Spec.map_comp (ofHom f) (ofHom g)).symm

theorem change_copy (t : disc d T ⟶ A) (k : Fin 3) :
    changeToComplex d ξ (triple_zero hu) ≫ copyPoint t k =
      copyPoint (transported ξ hu t) k := by
  apply Over.OverMorphism.ext
  change specMap (toComplex ξ (triple_zero hu)) ≫ specMap (inBlock (valRingCp p) T k) ≫ t.left =
    specMap (inBlock ℂ I k) ≫ specMap (toComplex ξ hu) ≫ t.left
  rw [← Category.assoc,← Category.assoc,spec_comp,spec_comp,toComplex_inBlock]

theorem transported_three (t : disc d T ⟶ A) :
    transported ξ (triple_zero hu) (three t) = three (transported ξ hu t) := by
  rw [transported,three,three,comp_lift,comp_lift,change_copy,change_copy,change_copy]

def slice (k : Fin 3) (v : Triple I → ℂ) : I → ℂ := fun i => v (k,i)

theorem rayMap_inBlock (k : Fin 3) (v : Triple I → ℂ) :
    (rayMap v).comp (inBlock ℂ I k) = rayMap (slice k v) := by
  apply RingHom.ext
  intro F
  rw [RingHom.comp_apply,rayMap_apply,rayMap_apply,inBlock_apply]
  have hh : subst (block k) F = rename (fun i => (k,i)) F := by
    rw [rename_eq_subst]
    rfl
  rw [hh,line_rename]
  rfl

theorem TaylorPoint.copy {q : disc b I ⟶ A} {x : (I → ℂ) → (Over.mk (Spec.map b) ⟶ A)}
    (hx : TaylorPoint q.left (fun w => (x w).left)) (k : Fin 3) :
    TaylorPoint (copyPoint q k).left (fun w => (x (slice k w)).left) := by
  constructor
  · have hh : HolomorphicAt (fun w => (x w).left) (slice k 0) := hx.hol
    apply hh.comp (g := slice k)
    apply AnalyticAt.pi
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Triple I => ℂ) (k,i)).analyticAt _
  intro v
  change IsTaylorArc _ (specMap (rayMap v) ≫ specMap (inBlock ℂ I k) ≫ q.left)
  rw [← Category.assoc,spec_comp,rayMap_inBlock]
  exact hx.along (slice k v)

end Colmez.Local.FrameReading
