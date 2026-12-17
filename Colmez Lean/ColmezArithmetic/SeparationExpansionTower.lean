import ColmezArithmetic.SeparationExpansionAdjusted
import ColmezArithmetic.SeparationExpansionLaw

/-!
# Power-section transport over a tower of number fields

The transition line is compared in the Picard group of the upper
level. Any frame of the difference line gives a common corrected
coefficient, with the same level-one analytic factor on all levels.
-/

noncomputable section
open New New.Space New.Variety NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ)

namespace TangentAt
variable {C ρ C' s t} {N : ℕ} {hN : N ≠ 0}
    (Z : C.TangentAt ρ C' s t 1 one_ne_zero)
    (W : C.TangentAt ρ C' s t N hN)

structure Link where
  m : W.D.A.left ⟶ Z.D.A.left
  pic : W.D.L.picClass = N^2 • Z.D.L.picClass.pull m
  base : Z.b.IdentitySquare W.b m
  base' : Z.b'.IdentitySquare W.b' m

namespace Link
variable {Z W} (h : Z.Link W)

theorem iso : ∃ f, (PowerBase.Comparison Z.D W.D h.m).IsFrame f := by
  apply LineBundle.picClass_eq_iff.mp
  rw [LineBundle.picClass_pow,← Pic.pull_picClass,h.pic]

theorem regular (q : W.D.Sections) :
    ∃ P : MvPowerSeries (InfinitePlace E) W.D.k,
      W.b.Along (Equiv.refl _) s (PowerBase.corrected Z.j W.j h.iso.choose q)
        (P.map W.b.embedding) ∧
      W.b'.Along (places E ρ).symm t (PowerBase.corrected Z.j W.j h.iso.choose q)
        (P.map W.b'.embedding) :=
  W.tangent.regular ρ W.fields (PowerBase.corrected_regular Z.j W.j _ h.iso.choose_spec q)
    (Z.V.comparison_inside W.V h.base) (Z.V'.comparison_inside W.V' h.base')

set_option maxHeartbeats 1700000 in
def reading {F G : Series E} (hf : Z.V.Root (Equiv.refl _) s F)
    (hg : Z.V'.Root (places E ρ).symm t G) :
    C.ReadingAt ρ C' s t F G N where
  D := W.D
  X := W.X
  Y := W.Y
  b := W.b
  b' := W.b'
  r := W.r
  fields := W.fields
  lattice := W.lattice
  lattice' := W.lattice'
  pull := W.pull
  pull' := W.pull'
  germ q := (h.regular q).choose
  expansion q v := hf.adjusted (PowerBase.corrected_regular Z.j W.j _ h.iso.choose_spec q)
    (Z.V.comparison_inside W.V h.base) q
    (Z.V.corrected_read W.V h.base h.iso.choose_spec (by rw [Z.lattice,W.lattice])
      Z.rigid W.rigid q)
    (h.regular q).choose_spec.1 (fun w => v (w,()))
  expansion' q v := hg.adjusted (PowerBase.corrected_regular Z.j W.j _ h.iso.choose_spec q)
    (Z.V'.comparison_inside W.V' h.base') q
    (Z.V'.corrected_read W.V' h.base' h.iso.choose_spec (by rw [Z.lattice',W.lattice'])
      Z.rigid' W.rigid' q)
    (h.regular q).choose_spec.2 (fun w => v (w,()))
  points := PowerBase.points_of_one W.b W.b' hN W.lattice W.lattice' W.m W.act W.act' W.point

end Link
end TangentAt
end IntegralSection.Chart
end Colmez.Vacuum
