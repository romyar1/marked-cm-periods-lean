import ColmezArithmetic.GoodDifferentialAction
import ColmezArithmetic.GoodNakayamaRows

/-!
# Compatibility of integral Jacobians with the residual cotangent pairing
-/

noncomputable section
namespace Colmez.Local.Good

open New IsLocalRing
open scoped Matrix Classical

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {J : Matrix T I ℂ_[p]}

theorem differential_pair (c u : T → valRingCp p) (x : I → ℂ_[p])
    (hu : ∀ j, (u j : ℂ_[p]) = (J *ᵥ x) j) :
    (valRingCp p).subtype (c ⬝ᵥ u) = differential J c ⬝ᵥ x := by
  have he : (valRingCp p).subtype ∘ u = J *ᵥ x := funext hu
  rw [RingHom.map_dotProduct,he,Matrix.dotProduct_mulVec]
  rfl

/-- If the image of a tangent and the image after acting by a CM
integer are both integral, the corresponding pairing on the special
fibre is equivariant. -/
theorem reduction_pair {c d u v : T → valRingCp p} {x y α : I → ℂ_[p]}
    (hu : ∀ j, (u j : ℂ_[p]) = (J *ᵥ x) j)
    (hv : ∀ j, (v j : ℂ_[p]) = (J *ᵥ y) j)
    (hy : y = α * x) (hd : differential J d = α * differential J c) :
    specialVector d ⬝ᵥ specialVector u = specialVector c ⬝ᵥ specialVector v := by
  have he : d ⬝ᵥ u = c ⬝ᵥ v := by
    apply (valRingCp p).subtype_injective
    rw [differential_pair d u x hu,differential_pair c v y hv,hd,hy]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  have h := congrArg (residue (valRingCp p)) he
  rw [RingHom.map_dotProduct,RingHom.map_dotProduct] at h
  exact h

end Colmez.Local.Good
