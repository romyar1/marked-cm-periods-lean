import ColmezArithmetic.SeparationVacuumPicard

/-!
# The theta group on a common algebraic model

A torsion lift on sections is a bijection. To see this, a power of
the lift is itself a lift of the identity and the identity operator
is proportional to that power. After a change of base, comparison
of the two composite line isomorphisms gives the same permutation
of algebraic sections up to a central scalar. See Axiom Math,
revision c578e9b1, `Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean`
for the use of proportionality in a related comparison.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical MonoidalCategory
namespace Colmez.Vacuum

theorem bijective_lift {k : Type} [Field k] {A : Over (Spec (of k))}
    [IsAbelianScheme A] [IsIntegral A.left] {I : Type} {L : LineBundle A.left I}
    {z : 𝟙_ (Over (Spec (of k))) ⟶ A} {m : ℕ} (hm : m ≠ 0) (hz : m • z = 0)
    (f : Module.End k (L.H0 k)) (hf : IsTranslationLift L z f) : Function.Bijective f := by
  have hi : IsTranslationLift L 0 (1 : Module.End k (L.H0 k)) := by simpa using hf.pow 0
  have hp : IsTranslationLift L 0 (f ^ m) := hz ▸ hf.pow m
  obtain ⟨a,ha⟩ := hi.exists_eq_smul (hasConstFunctions_of_isPullback .of_id_fst) hp
  refine ⟨hf.injective,fun r => ⟨a • (f ^ (m-1)) r,?_⟩⟩
  rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
  exact (ha r).symm

/-- A single power of a line on a model over a common algebraic
field. An algebraic section is its own label in each fibre. -/
structure PowerBase (N : ℕ) where
  k : Type
  [field : Field k]
  [number : NumberField k]
  A : Over (Spec (of k))
  [abelian : IsAbelianScheme A]
  [integral : IsIntegral A.left]
  I : Type
  L : LineBundle A.left I
  pulled : ∃ (I₀ : Type) (L₀ : LineBundle A.left I₀), L₀.picClass.ParallelogramLaw ∧
    L.picClass = (L₀.pull ((2 * N) • 𝟙 A).left).picClass
  J : Equiv.Perm (L.H0 k)

attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} (D : PowerBase N)

abbrev Sections : Type 1 := ↥(D.L.H0 D.k)
abbrev Points := 𝟙_ (Over (Spec (of D.k))) ⟶ D.A

theorem perm_exists (hN : N ≠ 0) (z : D.Points) (hz : (2 * N)^2 • z = 0) :
    ∃ G : Equiv.Perm D.Sections, IsSectionLift D.L D.L (translation z).left G := by
  obtain ⟨I₀,L₀,hpar,hcls⟩ := D.pulled
  have h : ∃ f : Module.End D.k D.Sections, IsTranslationLift D.L z f := by
    rw [exists_isTranslationLift_iff, hcls]
    exact pairing_zero hpar hz
  obtain ⟨f,hf⟩ := h
  exact ⟨Equiv.ofBijective f (bijective_lift (pow_ne_zero 2 (Nat.mul_ne_zero two_ne_zero hN))
    hz f hf),hf⟩

variable {E : Type} [Field E] [CMType E] [WeilData E] (X : PullbackModel E N D.Sections D.J)

structure FibreMap where
  base : Spec (of X.O) ⟶ Spec (of D.k)
  π : (Over.map base).obj X.A ⟶ D.A
  change : IsGroupBaseChange (R := ℤ) base π
  sections : IsSectionLift X.L D.L π.left X.sectionOf

variable (b : D.FibreMap X)

theorem represents (z : D.Points) (u : Unit → E)
    (hu : b.change.pullSection z = X.u.expMap (halfPoint N u))
    (G : Equiv.Perm D.Sections) (hG : IsSectionLift D.L D.L (translation z).left G)
    (f : Module.End X.O (X.L.H0 X.O)) (hf : IsTranslationLift X.L (X.u.expMap (halfPoint N u)) f) :
    X.Represents G f := by
  have h := hf.comp b.sections
  rw [← hu, b.change.translation_comp z] at h
  exact (b.sections.comp hG).exists_eq_smul (hasConstFunctions_of_isPullback b.change.isPullback) h

end PowerBase
end Colmez.Vacuum
