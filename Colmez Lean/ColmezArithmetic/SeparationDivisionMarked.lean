import ColmezArithmetic.SeparationDivisionAction
import ColmezArithmetic.SeparationDivisionGenerator

/-!
# Matching every rational translate from one marked division point

It suffices to compare the two readings of a single algebraic point
with finite address 1/N at level (2N)². Integral CM multiplication
provides every remaining division section.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
namespace PowerBase
variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E N D.Sections D.J} (b : D.FibreMap X)

theorem FibreMap.multiple {m : 𝓞 E → (D.A ⟶ D.A)} (h : b.IntegralAction m) (hN : N ≠ 0)
    (hX : X.u.lattice = realLattice E Unit)
    {g u : Unit → E} {z : D.Points} (hz : b.change.pullSection z = X.u.expMap (halfPoint N g))
    (a : 𝓞 E) (ha : Approximates (finiteImage ((a : E) • g)) N u) :
    b.change.pullSection (z ≫ (m a)) = X.u.expMap (halfPoint N u) := by
  rw [b.multiply h hz,← half_diagonal]
  symm
  rw [← sub_eq_zero,← map_sub,← X.u.eq_zero_iff,hX]
  exact half_congruent hN ha

variable {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {Y : PullbackModel (Fibre E ρ) N D.Sections D.J} (b' : D.FibreMap Y)

set_option maxHeartbeats 750000 in
theorem division_of_generator (hN : N ≠ 0) (hX : X.u.lattice = realLattice E Unit)
    (hY : Y.u.lattice = realLattice (Fibre E ρ) Unit)
    (m : 𝓞 E → (D.A ⟶ D.A)) (h : b.IntegralAction m) (h' : b'.IntegralAction m)
    {g : Unit → E} {g' : Unit → Fibre E ρ}
    (hg : Approximates (divisionAddress E N) N g)
    (hg' : Approximates (divisionAddress (Fibre E ρ) N) N g')
    (z : D.Points) (hz : b.change.pullSection z = X.u.expMap (halfPoint N g))
    (hz' : b'.change.pullSection z = Y.u.expMap (halfPoint N g'))
    (u : Unit → E) (u' : Unit → Fibre E ρ) (hu : N • u ∈ idealLattice E Unit)
    (hu' : Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u') :
    ∃ w : D.Points, b.change.pullSection w = X.u.expMap (halfPoint N u) ∧
      b'.change.pullSection w = Y.u.expMap (halfPoint N u') := by
  rw [mem_idealLattice,map_nsmul] at hu
  obtain ⟨a,y,hy,he⟩ := address_scalar hN hu
  have hx : Approximates (finiteImage u) N u := ⟨0,zero_mem _,by simp⟩
  exact ⟨_,b.multiple h hN hX hz a (address_approx a hy he hx hg),
    b'.multiple h' hN hY hz' a (address_approx (E := Fibre E ρ) a hy he hu' hg')⟩

end PowerBase
end Colmez.Vacuum
