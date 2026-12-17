import ColmezArithmetic.SeparationVacuumTheta

/-!
# A theta-group lift at the actual division point

The Picard calculation follows Axiom Math, revision c578e9b1,
`New/Derivatives/Vacuum/MarkedTranslationLift.lean`. Each argument
of the pairing contributes one factor of 2N. On the pullback this
kills the class of translation by the chosen half displacement.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum

theorem pairing_zero {O : Type} [CommRing O]
    {A : Over (Spec (of O))} [IsAbelianScheme A] {I : Type} {L : LineBundle A.left I}
    {q : ℕ} (h : L.picClass.ParallelogramLaw)
    {z : MonoidalCategoryStruct.tensorUnit (Over (Spec (of O))) ⟶ A} (hz : q ^ 2 • z = 0) :
    (L.pull (q • 𝟙 A).left).picClass.pairing (toUnit A ≫ z) (𝟙 A) = 0 := by
  have : IsAdditive (q • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  let x := toUnit A ≫ z
  change (L.picClass.pull (q • 𝟙 A).left).pairing x (𝟙 A) = 0
  rw [pairing_comp, comp_nsmul, Category.comp_id, Category.id_comp,
    h.pairing_nsmul_left, pairing_comm x, h.pairing_nsmul_left, pairing_comm (𝟙 A)]
  rw [← mul_smul, ← sq, ← h.pairing_nsmul_left]
  simp [x, ← comp_nsmul, hz, Pic.pairing]

attribute [local instance] PullbackModel.ring PullbackModel.arc PullbackModel.abelian
namespace PullbackModel
variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ} {R : Type 1} {J : Equiv.Perm R}
    (C : PullbackModel E N R J)

def Pulled : Prop :=
  C.u.lattice = realLattice E Unit ∧
    ∃ (I : Type) (L : LineBundle C.A.left I), L.picClass.ParallelogramLaw ∧
      C.L.picClass = (L.pull ((2 * N) • 𝟙 C.A).left).picClass

theorem lift_exists (hp : C.Pulled) (hN : N ≠ 0) {u : Unit → E} (hu : N • u ∈ idealLattice E Unit) :
    ∃ g : Module.End C.O (C.L.H0 C.O), IsTranslationLift C.L (C.u.expMap (halfPoint N u)) g := by
  obtain ⟨hL,I,L,hpar,hcls⟩ := hp
  have hz : (2 * N) ^ 2 • C.u.expMap (halfPoint N u) = 0 := by
    rw [← map_nsmul, ← C.u.eq_zero_iff, hL]
    exact half_torsion hN u hu
  rw [exists_isTranslationLift_iff, hcls]
  exact pairing_zero hpar hz

/-- A permutation of algebraic section labels gives the same
projective action as a geometric translation lift. -/
def Represents (G : Equiv.Perm R) (f : Module.End C.O (C.L.H0 C.O)) : Prop :=
  ∃ a : C.O, ∀ r, C.sectionOf (G r) = a • f (C.sectionOf r)

theorem projective_read (G : Equiv.Perm R) (u : Unit → E)
    (f : Module.End C.O (C.L.H0 C.O))
    (hf : IsTranslationLift C.L (C.u.expMap (halfPoint N u)) f) (hr : C.Represents G f) :
    ∃ c : ℂ, ∀ r, C.read (G r) = c •
      thetaShift (pullForm (multiplication E N) (fockForm _)) (halfPoint N u) (C.read r) := by
  obtain ⟨b,hb⟩ := exists_thetaEval_eq_smul_thetaShift C.u C.coords (halfPoint N u) f hf
  obtain ⟨a,ha⟩ := hr
  refine ⟨algebraMap C.O ℂ a * b,fun r => ?_⟩
  rw [read, ha, map_smul, hb]
  funext z
  simp only [read, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_assoc]
  rfl

theorem normalized_projective (hN : N ≠ 0) (G : Equiv.Perm R) (u : Unit → E)
    (f : Module.End C.O (C.L.H0 C.O))
    (hf : IsTranslationLift C.L (C.u.expMap (halfPoint N u)) f) (hr : C.Represents G f)
    (s : R) (v : TorusSpace E → ℂ) (hs : C.read s = v ∘ multiplication E N) :
    C.read (normalized G J s) = ratShift (-u) v ∘ multiplication E N := by
  obtain ⟨j,hj,he⟩ := C.inversion
  obtain ⟨d,hd⟩ := eval_inversion C.u C.coords j hj
  apply normalized_pullback hN u C.read G J (C.projective_read G u f hf hr) _ s v hs
  exact ⟨d,fun r => by rw [read, he, hd]; rfl⟩

end PullbackModel
end Colmez.Vacuum
