import ColmezArithmetic.SeparationExpansionOne

/-!
# Inversion on an algebraic power model

The parallelogram law gives symmetry over the field. A line
isomorphism above inversion then gives a permutation of all
sections. The calculation with pullback along the identity follows
Axiom Math c578e9b1, Apache 2.0, `Lib/Shimura/ThetaGroup.lean`.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

variable {k : Type} [Field k] {A : Over (Spec (of k))} [IsAbelianScheme A]
    {I : Type} {L : LineBundle A.left I}

lemma inversion_symmetric {c : Pic A.left} (hc : c.ParallelogramLaw) :
    c.pull (-𝟙 A).left = c := by
  have h := hc 0 (𝟙 A)
  rw [zero_add,zero_sub,atPoint_zero,smul_zero,add_zero,zero_add,two_smul,
    add_right_inj] at h
  simpa [Pic.atPoint] using h

lemma inversion_twice : (-𝟙 A).left ≫ (-𝟙 A).left = 𝟙 A.left := by
  rw [← Over.comp_left,AddGrpObj.comp_neg,Category.comp_id,neg_neg,Over.id_left]

theorem permutation_of_symmetric [IsIntegral A.left] (he : L.picClass = L.picClass.pull (-𝟙 A).left) :
    ∃ J : Equiv.Perm (L.H0 k), IsSectionLift L L (-𝟙 A).left J := by
  obtain ⟨T,hT⟩ := exists_isSectionLift (-𝟙 A) he
  have h2 := hT.comp hT
  rw [inversion_twice] at h2
  have hi : IsSectionLift L L (𝟙 A.left) (1 : Module.End k (L.H0 k)) := by
    have hid : ⇑(pullSections (f := 𝟙 A.left) (RingHom.id k) (by simp) (.refl L) :
        L.H0 k →ₗ[k] L.H0 k) = ⇑(1 : Module.End k (L.H0 k)) := by
      ext s i B t
      exact congrArg (s.val i B) (Category.comp_id t)
    rw [← hid]
    exact isSectionLift_pullSections _ _ _
  obtain ⟨c,hc⟩ := hi.exists_eq_smul (hasConstFunctions_of_isPullback .of_id_fst) h2
  have inv : Function.Bijective T := by
    constructor
    · intro x y hxy
      exact (hc x).trans ((congrArg (fun z => c • T z) hxy).trans (hc y).symm)
    · intro y
      exact ⟨c • T y,by rw [map_smul]; exact (hc y).symm⟩
  exact ⟨Equiv.ofBijective T inv,hT⟩

end Colmez.Vacuum
