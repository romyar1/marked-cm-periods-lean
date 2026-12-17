import ColmezArithmetic.SeparationVacuumScheme
import ColmezArithmetic.SeparationVacuumSectionPull

/-!
# The similitude comparison from a commuting square

A morphism of the two power models commutes with the arc maps.
On the uniformising spaces it acts by the marked embeddings of the
given integral endomorphism. The comparison of section readings and
all their directional Taylor coefficients follows from these data.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {b : ℕ} {D : PowerBase 1} {D' : PowerBase b}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E b D'.Sections D'.J}
    (i : D.FibreMap X) (j : D'.FibreMap Y)

def FibreMap.Realizes (f : D'.A.left ⟶ D.A.left) (a : 𝓞 E) : Prop :=
  ∃ g : Y.A.left ⟶ X.A.left, g ≫ i.π.left = j.π.left ≫ f ∧
    ∀ z, atGeneric X.u.expMap (diagonal a z) = atGeneric Y.u.expMap z ≫ g

set_option maxHeartbeats 900000 in
theorem FibreMap.taylor_square {f : D'.A.left ⟶ D.A.left} {T : D.Sections → D'.Sections}
    (hT : IsSectionLift D'.L D.L f T) (a : 𝓞 E)
    (ha : (a : E) * star (a : E) = ((b ^ 2 : ℕ) : E)) (h : i.Realizes j f a)
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit)
    (p : D.Sections) (s : InfinitePlace E → ℂ) :
    ∃ c : ℂ, ∀ v, arcTaylor (X.read p) s (diagonal a v) = c • arcTaylor (Y.read (T p)) s v := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨U,k,hU,hk⟩ := i.square j hT g hg
  have hpair := X.sectionPull_of_lift Y a g he U hU (X.sectionOf p)
  obtain ⟨c,hc⟩ := X.taylor_of_sectionPull Y a ha hX hY hpair s
  have hread : thetaEval Y.coords (U (X.sectionOf p)) = algebraMap Y.O ℂ k • Y.read (T p) := by
    rw [hk,map_smul]
    funext z
    simp only [PullbackModel.read,Pi.smul_apply,smul_eq_mul,Algebra.smul_def]
  refine ⟨c * algebraMap Y.O ℂ k,fun v => ?_⟩
  rw [PullbackModel.read,hc,hread,arcTaylor_mul,smul_smul]

end PowerBase
end Colmez.Vacuum
