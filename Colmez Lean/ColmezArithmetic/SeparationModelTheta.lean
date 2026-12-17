import ColmezArithmetic.SeparationModelCover

/-!
# Transporting the level-one theta system along multiplication

The complex uniformization is unchanged. The coordinate functions
are precomposed with multiplication by N, and the algebraic line is
pulled back by the same endomorphism.
-/
noncomputable section
open New New.Variety New.LineBundle NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

variable {E : Type} [Field E] [CMType E] {R : Type 1} {J : Equiv.Perm R}
    (X : PullbackModel E 1 R J) (N : ℕ)

def dilate (E : Type) [Field E] [CMType E] (N : ℕ) : TorusSpace E →L[ℂ] TorusSpace E :=
  N • ContinuousLinearMap.id ℂ _

lemma dilate_mul (z : TorusSpace E) : multiplication E 1 (dilate E N z) = multiplication E N z := by
  change (2 * 1 : ℕ) • (N • z) = (2 * N) • z
  rw [smul_smul,mul_one]

theorem PullbackModel.dilate_point (z : TorusSpace E) :
    atGeneric X.u.expMap (dilate E N z) =
      atGeneric X.u.expMap z ≫ (N • 𝟙 X.A).left := by
  change atGeneric X.u.expMap (N • z) = _
  simp only [atGeneric,map_nsmul,← Over.comp_left,AddMonObj.comp_nsmul,Category.comp_id]

set_option maxHeartbeats 850000 in
theorem PullbackModel.dilate_coords :
    HasThetaCoords X.u.lattice (atGeneric X.u.expMap) (X.L.pull (N • 𝟙 X.A).left)
      (pullForm (multiplication E N) (fockForm _)) (X.χ ∘ dilate E N) (X.θ ∘ dilate E N) := by
  have hc := X.coords.pull (dilate E N) (X.dilate_point N)
    (L' := X.u.lattice) (fun l hl => X.u.lattice.toAddSubmonoid.nsmul_mem hl N)
  have h : pullForm (dilate E N) (pullForm (multiplication E 1) (fockForm _)) =
      pullForm (multiplication E N) (fockForm _) := by
    ext z y
    change fockForm _ (multiplication E 1 (dilate E N z)) (multiplication E 1 (dilate E N y)) =
      fockForm _ (multiplication E N z) (multiplication E N y)
    rw [dilate_mul,dilate_mul]
  rw [h] at hc
  exact hc

end Colmez.Vacuum
