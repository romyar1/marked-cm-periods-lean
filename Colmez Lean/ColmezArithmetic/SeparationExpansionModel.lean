import ColmezArithmetic.SeparationExpansionRead
import ColmezArithmetic.SeparationExpansionDescent
import ColmezArithmetic.SeparationDivisionPoint

/-!
# The algebraic input at one power level

The input is first order on the marked tangent space and uses
one division point with its CM action. The common section germs
and all of their transported coefficients are constructed.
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

structure TangentAt (N : ℕ) (hN : N ≠ 0) where
  D : PowerBase N
  X : PullbackModel E N D.Sections D.J
  Y : PullbackModel (Fibre E ρ) N D.Sections D.J
  b : D.FibreMap X
  b' : D.FibreMap Y
  r : D.Sections
  fields : b'.embedding = (ρ : ℂ →+* ℂ).comp b.embedding
  lattice : X.u.lattice = realLattice E Unit
  lattice' : Y.u.lattice = realLattice (Fibre E ρ) Unit
  pull : X.read r = C.read H.S ∘ multiplication E N
  pull' : Y.read r = C'.read H.S ∘ multiplication (Fibre E ρ) N
  j : D.I
  V : b.LocalFrame j
  V' : b'.LocalFrame j
  rigid : V.factor 0 = 1
  rigid' : V'.factor 0 = 1
  tangent : b.CommonTangent b' (Equiv.refl _) (places E ρ).symm s t
  m : 𝓞 E → (D.A ⟶ D.A)
  act : b.IntegralAction m
  act' : b'.IntegralAction m
  point : ∃ z : D.Points, b.ReadsGenerator hN z ∧ b'.ReadsGenerator hN z

namespace TangentAt
variable {C ρ C' s t} {N : ℕ} {hN : N ≠ 0}
    (Z : C.TangentAt ρ C' s t 1 one_ne_zero)
    (W : C.TangentAt ρ C' s t N hN)

def Power : Prop := Z.V.IsPower W.V ∧ Z.V'.IsPower W.V'

theorem regular (q : W.D.Sections) :
    ∃ P : MvPowerSeries (InfinitePlace E) W.D.k,
      W.b.Along (Equiv.refl _) s (q.val W.j) (P.map W.b.embedding) ∧
      W.b'.Along (places E ρ).symm t (q.val W.j) (P.map W.b'.embedding) :=
  W.tangent.regular ρ W.fields (q.property.1.1 W.j) W.V.inside W.V'.inside

set_option maxHeartbeats 1000000 in
def reading {F G : Series E} (hf : Z.V.Root (Equiv.refl _) s F)
    (hg : Z.V'.Root (places E ρ).symm t G) (hp : Z.Power W) :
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
  germ q := (W.regular q).choose
  expansion q v := hf.expansion hp.1 (by rw [Z.lattice,W.lattice]) Z.rigid W.rigid
    q (W.regular q).choose_spec.1 (fun w => v (w,()))
  expansion' q v := hg.expansion hp.2 (by rw [Z.lattice',W.lattice']) Z.rigid' W.rigid'
    q (W.regular q).choose_spec.2 (fun w => v (w,()))
  points := PowerBase.points_of_one W.b W.b' hN W.lattice W.lattice' W.m W.act W.act' W.point

end TangentAt
end IntegralSection.Chart
end Colmez.Vacuum
