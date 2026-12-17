import ColmezArithmetic.SeparationVacuumTranslation
import Lib.Shimura.ArcExtension

/-!
# Inversion and translation in algebraic theta coordinates

Apply the frame comparison of Axiom Math, revision c578e9b1,
`Lib/Shimura/ArcExtension.lean`, to inversion. Pullback of the
Hermitian form by minus the identity leaves it unchanged. Together
with the translation comparison this removes both central scalars.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

section Inversion
variable {V ι O : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
    {A : Over (Spec (of O))} [IsAbelianScheme A] {L : LineBundle A.left ι}
    (u : Uniformisation A V) {B : ThetaTori.LatticeForm u.lattice}
    {χ : V → ℂ} {θ : V → ι → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)

theorem eval_inversion (J : Module.End O (L.H0 O)) (hJ : IsSectionLift L L (-𝟙 A).left J) :
    ∃ c : ℂ, ∀ r : L.H0 O, thetaEval h (J r) = c • reflect (thetaEval h r) := by
  let Q : V →L[ℂ] V := -ContinuousLinearMap.id ℂ V
  have hQ (z : V) : Q z = -z := rfl
  have he (z : V) : atGeneric u.expMap (Q z) = atGeneric u.expMap z ≫ (-𝟙 A).left := by
    simp only [hQ, map_neg, atGeneric, ← Over.comp_left, AddGrpObj.comp_neg, Category.comp_id]
  have hl (l : V) (hl : l ∈ u.lattice) : Q l ∈ u.lattice := u.lattice.neg_mem hl
  obtain ⟨w,hw,hpull⟩ := hJ
  obtain ⟨_,_,c,hc⟩ := h.riemannForm_eq_of_isFrame (h.pull Q he hl) hw
    u.holomorphicAt u.atGeneric_add_of_mem
  refine ⟨c,fun r => (thetaEval_eq_iff h _ _).mpr fun i z hi => ?_⟩
  obtain ⟨a,ha⟩ := (h.hasFieldCoords (Q z)).exists_ne_zero
  have hx := hpull r i a (of ℂ) (atGeneric u.expMap z)
    ((h.hasFieldCoords z i).1.mpr (isUnit_iff_ne_zero.mpr hi))
    (by rw [← he]; exact (h.hasFieldCoords _ a).1.mpr (isUnit_iff_ne_zero.mpr ha))
  have hw' := hc i a z hi ha
  rw [hx, hw', ← he, (thetaEval_eq_iff h r _).mp rfl a (Q z) ha]
  change c * Complex.exp ((B z z - B (-z) (-z)) / 2) * θ (Q z) a / θ z i *
    (thetaEval h r (Q z) / θ (Q z) a) = c * thetaEval h r (Q z) / θ z i
  have hB : B (-z) (-z) = B z z := by simp
  rw [hB, sub_self, zero_div, Complex.exp_zero]
  field_simp

end Inversion

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- A common set of section labels R, read on the [2N] pullback
in one complex fibre. Inversion is an algebraic line isomorphism. -/
structure PullbackModel (E : Type) [Field E] [CMType E] (N : ℕ) (R : Type 1) (J : Equiv.Perm R) where
  O : Type
  [ring : CommRing O]
  [arc : ValuativeArc O]
  A : Over (Spec (of O))
  [abelian : IsAbelianScheme A]
  I : Type
  L : LineBundle A.left I
  u : Uniformisation A (TorusSpace E)
  χ : TorusSpace E → ℂ
  θ : TorusSpace E → I → ℂ
  coords : HasThetaCoords u.lattice (atGeneric u.expMap) L
    (pullForm (multiplication E N) (fockForm _)) χ θ
  sectionOf : R → L.H0 O
  inversion : ∃ j : Module.End O (L.H0 O), IsSectionLift L L (-𝟙 A).left j ∧
    ∀ r, sectionOf (J r) = j (sectionOf r)

attribute [local instance] PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PullbackModel
variable {N : ℕ} {R : Type 1} {J : Equiv.Perm R} (C : PullbackModel E N R J)

def read (r : R) := thetaEval C.coords (C.sectionOf r)

def Lifts (G : Equiv.Perm R) (u : Unit → E) : Prop :=
  ∃ g : Module.End C.O (C.L.H0 C.O), IsTranslationLift C.L (C.u.expMap (halfPoint N u)) g ∧
    ∀ r, C.sectionOf (G r) = g (C.sectionOf r)

theorem normalized_read (hN : N ≠ 0) (G : Equiv.Perm R) (u : Unit → E)
    (hG : C.Lifts G u) (s : R) (f : TorusSpace E → ℂ)
    (hs : C.read s = f ∘ multiplication E N) :
    C.read (normalized G J s) = ratShift (-u) f ∘ multiplication E N := by
  obtain ⟨j,hj,he⟩ := C.inversion
  obtain ⟨g,hg,he'⟩ := hG
  obtain ⟨c,hc⟩ := exists_thetaEval_eq_smul_thetaShift C.u C.coords (halfPoint N u) g hg
  obtain ⟨d,hd⟩ := eval_inversion C.u C.coords j hj
  apply normalized_pullback hN u C.read G J _ _ s f hs
  · exact ⟨c,fun r => by rw [read, he', hc]; rfl⟩
  · exact ⟨d,fun r => by rw [read, he, hd]; rfl⟩

end PullbackModel
end Colmez.Vacuum
