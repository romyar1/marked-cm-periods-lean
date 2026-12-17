import ColmezArithmetic.SeparationVacuumEndomorphism

/-!
# Reading a section through an algebraic similitude

We need only the pullback identity for a pair of sections in the
local trivialisations of their line bundles. The Hermitian forms
agree, so the frame comparison of Axiom Math, revision c578e9b1,
has constant scalar.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PullbackModel
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {R S : Type 1} {J : Equiv.Perm R} {J' : Equiv.Perm S} {b : ℕ}
    (X : PullbackModel E 1 R J) (Y : PullbackModel E b S J')

/-- The isomorphism of the two line bundles carries the pullback of
the first section to the second, on every common affine chart. -/
def SectionPull (a : 𝓞 E) (p : X.L.H0 X.O) (q : Y.L.H0 Y.O) : Prop :=
  ∃ (f : Y.A.left ⟶ X.A.left) (u : X.I × Y.I → PointFn Y.A.left),
    (∀ z, atGeneric X.u.expMap (diagonal a z) = atGeneric Y.u.expMap z ≫ f) ∧
    ((X.L.pull f).mul Y.L.inv).IsFrame u ∧
    ∀ (i : X.I) (j : Y.I) (B : CommRingCat) (t : Spec B ⟶ Y.A.left),
      LandsIn (t ≫ f) (X.L.opens i) → LandsIn t (Y.L.opens j) →
        p.val i B (t ≫ f) = u (i,j) B t * q.val j B t

omit [WeilData E] in
theorem sectionPull_of_lift (a : 𝓞 E) (f : Y.A.left ⟶ X.A.left)
    (he : ∀ z, atGeneric X.u.expMap (diagonal a z) = atGeneric Y.u.expMap z ≫ f)
    (U : X.L.H0 X.O → Y.L.H0 Y.O) (hU : IsSectionLift Y.L X.L f U) (p : X.L.H0 X.O) :
    X.SectionPull Y a p (U p) := by
  obtain ⟨u,hu,hpull⟩ := hU
  let w : X.I × Y.I → PointFn Y.A.left := fun ij B t => Ring.inverse (u ij.swap B t)
  refine ⟨f,w,he,?_,fun i j B t hi hj => ?_⟩
  · apply hu.inv.comp_of_le Prod.swap
    · rintro ⟨i,j⟩
      simp [inf_comm]
    · rintro ⟨i,j⟩ ⟨i',j'⟩ B t _ _
      simp [mul_comm]
  · have h : LandsIn t ((Y.L.mul (X.L.pull f).inv).opens (j,i)) := by
      simp [hi,hj]
    rw [hpull p j i B t hj hi]
    change _ = Ring.inverse (u (j,i) B t) * (u (j,i) B t * _)
    rw [← mul_assoc,Ring.inverse_mul_cancel _ (hu.2 _ _ _ h),one_mul]

set_option maxHeartbeats 1200000 in
theorem read_of_sectionPull (a : 𝓞 E) (ha : (a : E) * star (a : E) = ((b ^ 2 : ℕ) : E))
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit)
    {p : X.L.H0 X.O} {q : Y.L.H0 Y.O} (h : X.SectionPull Y a p q) :
    ∃ c : ℂ, thetaEval X.coords p ∘ diagonal a = c • thetaEval Y.coords q := by
  obtain ⟨f,u,he,hw,hpull⟩ := h
  have hl : ∀ z ∈ Y.u.lattice, diagonal a z ∈ X.u.lattice := by
    rw [hX,hY]
    exact fun _ hz => diagonal_lattice a hz
  obtain ⟨_,_,c,hc⟩ := (X.coords.pull (diagonal a) he hl).riemannForm_eq_of_isFrame
    Y.coords hw Y.u.holomorphicAt Y.u.atGeneric_add_of_mem
  refine ⟨c,funext fun z => ?_⟩
  obtain ⟨i,hi⟩ := (X.coords.hasFieldCoords (diagonal a z)).exists_ne_zero
  obtain ⟨j,hj⟩ := (Y.coords.hasFieldCoords z).exists_ne_zero
  have hp := hpull i j (of ℂ) (atGeneric Y.u.expMap z)
    (by rw [← he]; exact (X.coords.hasFieldCoords _ i).1.mpr (isUnit_iff_ne_zero.mpr hi))
    ((Y.coords.hasFieldCoords _ j).1.mpr (isUnit_iff_ne_zero.mpr hj))
  have hp' := (thetaEval_eq_iff X.coords p (thetaEval X.coords p)).mp rfl i _ hi
  have hq' := (thetaEval_eq_iff Y.coords q (thetaEval Y.coords q)).mp rfl j _ hj
  rw [← he, hp', hq',hc i j z hi hj] at hp
  change thetaEval X.coords p (diagonal a z) / X.θ (diagonal a z) i =
    c * Complex.exp ((pullForm (multiplication E 1) (fockForm _) (diagonal a z) (diagonal a z) -
      pullForm (multiplication E b) (fockForm _) z z) / 2) * Y.θ z j / X.θ (diagonal a z) i *
      (thetaEval Y.coords q z / Y.θ z j) at hp
  rw [diagonal_norm a b ha,sub_self,zero_div,Complex.exp_zero] at hp
  change thetaEval X.coords p (diagonal a z) = c * thetaEval Y.coords q z
  field_simp at hp
  exact hp

theorem taylor_of_sectionPull (a : 𝓞 E) (ha : (a : E) * star (a : E) = ((b ^ 2 : ℕ) : E))
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit)
    {p : X.L.H0 X.O} {q : Y.L.H0 Y.O} (h : X.SectionPull Y a p q) (s : InfinitePlace E → ℂ) :
    ∃ c : ℂ, ∀ v, arcTaylor (thetaEval X.coords p) s (diagonal a v) = c • arcTaylor (thetaEval Y.coords q) s v := by
  obtain ⟨c,hc⟩ := X.read_of_sectionPull Y a ha hX hY h
  refine ⟨c,fun v => ?_⟩
  rw [← arcTaylor_mul, ← hc]
  apply congrArg taylorAtZero
  funext z
  apply congrArg (thetaEval X.coords p)
  funext i
  rw [diagonal_apply,diagonal_apply]
  ring

end PullbackModel
end Colmez.Vacuum
