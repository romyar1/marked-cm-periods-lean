import ColmezArithmetic.SeparationDivisionMarked

/-!
# The single algebraic point required at each power level

The two generic fibres must read the same algebraic division
point at the marked generator. The remaining points in
`IntegralSection.Chart.ReadingAt` then follow by CM multiplication.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
variable {N : ℕ}

def divisionGenerator (E : Type) [Field E] [CMType E] [WeilData E] (hN : N ≠ 0) : Unit → E :=
  (rational_approx (divisionAddress E N) hN).choose

namespace PowerBase
variable {D : PowerBase N} {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E N D.Sections D.J} (b : D.FibreMap X)

def FibreMap.ReadsGenerator (hN : N ≠ 0) (z : D.Points) : Prop :=
  atGeneric X.u.expMap (halfPoint N (divisionGenerator E hN)) ≫ b.projection =
    X.arc.genericPt ≫ b.base ≫ z.left

theorem FibreMap.generator_of_generic {hN : N ≠ 0} {z : D.Points} (h : b.ReadsGenerator hN z) :
    b.change.pullSection z = X.u.expMap (halfPoint N (divisionGenerator E hN)) := by
  apply bijective_restrict_genericPt.1
  apply b.change.pointEquiv.injective
  apply Over.OverMorphism.ext
  change (toUnit (Over.mk X.arc.genericPt) ≫ b.change.pullSection z).left ≫ b.projection =
    atGeneric X.u.expMap (halfPoint N (divisionGenerator E hN)) ≫ b.projection
  rw [show atGeneric _ _ ≫ b.projection = _ from h,Over.comp_left,Category.assoc]
  exact congrArg (fun f => X.arc.genericPt ≫ f) (b.change.pullSection_comp z)

variable {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {Y : PullbackModel (Fibre E ρ) N D.Sections D.J} (b' : D.FibreMap Y)

theorem points_of_one (hN : N ≠ 0) (hX : X.u.lattice = realLattice E Unit)
    (hY : Y.u.lattice = realLattice (Fibre E ρ) Unit)
    (m : 𝓞 E → (D.A ⟶ D.A)) (h : b.IntegralAction m) (h' : b'.IntegralAction m)
    (hp : ∃ z : D.Points, b.ReadsGenerator hN z ∧ b'.ReadsGenerator hN z) :
    ∀ (u : Unit → E) (u' : Unit → Fibre E ρ), N • u ∈ idealLattice E Unit →
      Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u' →
      ∃ w : D.Points, b.change.pullSection w = X.u.expMap (halfPoint N u) ∧
        b'.change.pullSection w = Y.u.expMap (halfPoint N u') := by
  obtain ⟨z,hz,hz'⟩ := hp
  exact division_of_generator b b' hN hX hY m h h'
    (rational_approx (divisionAddress E N) hN).choose_spec
    (rational_approx (divisionAddress (Fibre E ρ) N) hN).choose_spec z
    (b.generator_of_generic hz) (b'.generator_of_generic hz')

end PowerBase
end Colmez.Vacuum
