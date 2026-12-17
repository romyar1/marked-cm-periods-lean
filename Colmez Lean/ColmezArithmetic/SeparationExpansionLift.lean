import ColmezArithmetic.SeparationExpansionLine
import ColmezArithmetic.SeparationVacuumSquare

/-!
# A scalar common to all sections in a similitude comparison

On the arc, one isomorphism of the two lines provides a single
scalar for every section. It will be computed with a section
that does not vanish at the origin.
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

set_option maxHeartbeats 1200000 in
theorem read_of_lift (a : 𝓞 E) (ha : (a : E) * star (a : E) = ((b ^ 2 : ℕ) : E))
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit)
    (f : Y.A.left ⟶ X.A.left)
    (he : ∀ z, atGeneric X.u.expMap (diagonal a z) = atGeneric Y.u.expMap z ≫ f)
    (U : X.L.H0 X.O → Y.L.H0 Y.O) (hU : IsSectionLift Y.L X.L f U) :
    ∃ c : ℂ, ∀ p : X.L.H0 X.O, thetaEval X.coords p ∘ diagonal a =
      c • thetaEval Y.coords (U p) := by
  obtain ⟨u,hu,hpull⟩ := hU
  let w : X.I × Y.I → PointFn Y.A.left := fun ij B t => Ring.inverse (u ij.swap B t)
  have hw : ((X.L.pull f).mul Y.L.inv).IsFrame w := Line.inverse hu
  have hread (p : X.L.H0 X.O) (i : X.I) (j : Y.I) (B : CommRingCat) (t : Spec B ⟶ Y.A.left)
      (hi : LandsIn (t ≫ f) (X.L.opens i)) (hj : LandsIn t (Y.L.opens j)) :
      p.val i B (t ≫ f) = w (i,j) B t * (U p).val j B t := by
    have h : LandsIn t ((Y.L.mul (X.L.pull f).inv).opens (j,i)) := by simp [hi,hj]
    rw [hpull p j i B t hj hi]
    change _ = Ring.inverse (u (j,i) B t) * (u (j,i) B t * _)
    rw [← mul_assoc,Ring.inverse_mul_cancel _ (hu.2 _ _ _ h),one_mul]
  have hl : ∀ z ∈ Y.u.lattice, diagonal a z ∈ X.u.lattice := by
    rw [hX,hY]
    exact fun _ hz => diagonal_lattice a hz
  obtain ⟨_,_,c,hc⟩ := (X.coords.pull (diagonal a) he hl).riemannForm_eq_of_isFrame
    Y.coords hw Y.u.holomorphicAt Y.u.atGeneric_add_of_mem
  refine ⟨c,fun p => funext fun z => ?_⟩
  let q := U p
  obtain ⟨i,hi⟩ := (X.coords.hasFieldCoords (diagonal a z)).exists_ne_zero
  obtain ⟨j,hj⟩ := (Y.coords.hasFieldCoords z).exists_ne_zero
  have hp := hread p i j (of ℂ) (atGeneric Y.u.expMap z)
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

end PullbackModel

attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y}

set_option maxHeartbeats 1100000 in
theorem Realizes.read_lift {f : D'.A.left ⟶ D.A.left} {T : D.Sections → D'.Sections}
    {a : 𝓞 E} (h : b.Realizes b' f a) (hT : IsSectionLift D'.L D.L f T)
    (ha : (a : E) * star (a : E) = ((N ^ 2 : ℕ) : E))
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit) :
    ∃ c : ℂ, ∀ q : D.Sections, X.read q ∘ diagonal a = c • Y.read (T q) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨U,k,hU,hk⟩ := b.square b' hT g hg
  obtain ⟨c,hc⟩ := X.read_of_lift Y a ha hX hY g he U hU
  refine ⟨c * algebraMap Y.O ℂ k,fun q => ?_⟩
  have hread : thetaEval Y.coords (U (X.sectionOf q)) = algebraMap Y.O ℂ k • Y.read (T q) := by
    rw [hk,map_smul]
    funext z
    simp only [PullbackModel.read,Pi.smul_apply,smul_eq_mul,Algebra.smul_def]
  rw [PullbackModel.read,hc,hread,smul_smul]

end PowerBase.FibreMap
end Colmez.Vacuum
