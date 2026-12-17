import ColmezArithmetic.SeparationExpansionTower
import ColmezArithmetic.SeparationExpansionPeriods

/-!
# From marked period axes to the geometric law

The Hodge chart on the original integral model supplies an étale
coordinate system at every power level. The two uniformizations
specify the marked period axes in that chart.
-/

noncomputable section
open New New.Arakelov New.Space New.Variety NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (i : InfinitePlace E → Fin n) (s t : InfinitePlace E → ℂ)

structure Level (N : ℕ) (hN : N ≠ 0) where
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
  κ : L →+* D.k
  p : (Over.map (specMap κ ≫ genericBase L)).obj D.A ⟶ B.A
  change : IsGroupBaseChange (R := ℤ) (specMap κ ≫ genericBase L) p
  axes : b.PeriodAxes (Equiv.refl _) s B κ p i σ
  axes' : b'.PeriodAxes (places E ρ).symm t B κ p i ((ρ : ℂ →+* ℂ).comp σ)
  m : 𝓞 E → (D.A ⟶ D.A)
  act : b.IntegralAction m
  act' : b'.IntegralAction m
  point : ∃ z : D.Points, b.ReadsGenerator hN z ∧ b'.ReadsGenerator hN z

namespace Level
variable {B C ρ C' i s t} {N : ℕ} {hN : N ≠ 0}

def tangentAt (W : C.Level B ρ C' i s t N hN) : C.TangentAt ρ C' s t N hN where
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
  j := W.j
  V := W.V
  V' := W.V'
  rigid := W.rigid
  rigid' := W.rigid'
  tangent := PowerBase.FibreMap.common_of_periods W.change W.axes W.axes'
  m := W.m
  act := W.act
  act' := W.act'
  point := W.point

end Level

def TowerLaw : Prop :=
  ∃ (Z : ∀ (N : ℕ) (hN : N ≠ 0), C.Level B ρ C' i s t N hN) (a : Similitude E),
    (∀ N hN, Nonempty ((Z 1 one_ne_zero).tangentAt.Link (Z N hN).tangentAt)) ∧
    TangentAt.Square a (Z 1 one_ne_zero).tangentAt (Z a.b (by have := a.large; omega)).tangentAt

set_option maxHeartbeats 1350000 in
theorem geometric_of_tower (h : C.TowerLaw B ρ C' i s t) : C.GeometricLaw ρ C' s t := by
  obtain ⟨Z,a,hpower,hsq⟩ := h
  let X := (Z 1 one_ne_zero).tangentAt
  obtain ⟨F,hF⟩ := X.V.root_exists (Equiv.refl _) s X.rigid
  obtain ⟨G,hG⟩ := X.V'.root_exists (places E ρ).symm t X.rigid'
  exact ⟨F,G,a,fun N hN => (Classical.choice (hpower N hN)).reading hF hG,hF.1,hG.1,hsq⟩

end IntegralSection.Chart
end Colmez.Vacuum
