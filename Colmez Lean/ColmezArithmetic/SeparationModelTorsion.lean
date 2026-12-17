import ColmezArithmetic.SeparationModelDivision
import ColmezArithmetic.SeparationModelValuation

/-!
# The complex division generators

Their denominators are cleared by (2N)². A conjugacy of the two
points on the original Hodge model gives the same conjugacy on
the level-one variety, without imposing any further lift data.
-/
noncomputable section
open New New.Space New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ}

theorem generator_torsion (hN : N ≠ 0) :
    (2*N)^2 • halfPoint N (divisionGenerator E hN) ∈ realLattice E Unit := by
  apply half_torsion hN
  have h : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
    (rational_approx (divisionAddress E N) hN).choose_spec
  obtain ⟨y,hy,he⟩ := h
  rw [mem_idealLattice,map_nsmul,he,smul_add,address_clear hN]
  exact add_mem (fun i => one_mem _) (nsmul_mem (nsmul_mem hy _) _)

namespace IntegralSection.Chart
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))

def MarkedDivision : Prop :=
  ∀ (N : ℕ) (hN : N ≠ 0),
    (C'.e (halfPoint N (divisionGenerator (Fibre E ρ) hN))).left =
      specMap (ρ : ℂ →+* ℂ) ≫ (C.e (halfPoint N (divisionGenerator E hN))).left

namespace Framed
variable {C ρ C'} (Z : C.Framed B ρ C' 1 one_ne_zero)

def generatorPoint (hN : N ≠ 0) : Over.mk (specMap Z.b.embedding) ⟶ Z.D.A :=
  Over.homMk (Z.b.point (halfPoint N (divisionGenerator E hN))) (Z.b.point_base _)

theorem generator_killed (hN : N ≠ 0) :
    Z.generatorPoint hN ≫ ((2*N)^2 • 𝟙 Z.D.A) = 0 := by
  let v := halfPoint N (divisionGenerator E hN)
  let P := Z.b.change.pointEquiv (toUnit (Over.mk Z.X.arc.genericPt) ≫ Z.X.u.expMap v)
  have he : (2*N)^2 • Z.X.u.expMap v = 0 := by
    rw [← map_nsmul,← Z.X.u.eq_zero_iff,Z.lattice]
    exact generator_torsion hN
  have hP : (2*N)^2 • P = 0 := by
    unfold P
    rw [← map_nsmul,← AddMonObj.comp_nsmul,he,AddMonObj.comp_zero,map_zero]
  let f : Over.mk (specMap Z.b.embedding) ⟶ (Over.map Z.b.base).obj (Over.mk Z.X.arc.genericPt) :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact Z.b.base_map)
  have hgen : Z.generatorPoint hN = f ≫ P := by
    apply Over.OverMorphism.ext
    change (Z.generatorPoint hN).left = 𝟙 _ ≫ P.left
    rw [Category.id_comp]
    rfl
  rw [AddMonObj.comp_nsmul,Category.comp_id,hgen,← AddMonObj.comp_nsmul,hP,AddMonObj.comp_zero]

theorem generator_conjugate (h : C.MarkedDivision ρ C') (hN : N ≠ 0) :
    Z.b'.point (halfPoint N (divisionGenerator (Fibre E ρ) hN)) =
      specMap (ρ : ℂ →+* ℂ) ≫ (Z.generatorPoint hN).left := by
  apply Z.change.isPullback.hom_ext
  · rw [Category.assoc,Z.uniform']
    exact (h N hN).trans (congrArg (specMap (ρ : ℂ →+* ℂ) ≫ ·) (Z.uniform _).symm)
  · rw [PowerBase.FibreMap.point_base,Category.assoc,Over.w,Z.fields]
    exact Spec.map_comp (ofHom Z.b.embedding) (ofHom (ρ : ℂ →+* ℂ))

end Framed
end IntegralSection.Chart
end Colmez.Vacuum
