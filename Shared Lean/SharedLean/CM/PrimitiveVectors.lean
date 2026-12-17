import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Counting primitive vectors over a product of finite fields

A vector is primitive exactly when its specialization at each factor
is nonzero. The factors may all have the same characteristic.
-/
noncomputable section
open scoped Classical
namespace SharedLean.CM
variable (ι P k : Type*) [Field k]

def primitiveEquiv :
    {y : ι → P → k // ∀ p, ∃ i, IsUnit (y i p)} ≃ (P → {x : ι → k // x ≠ 0}) where
  toFun y p := ⟨fun i => y.val i p,by
    obtain ⟨i,hi⟩ := y.prop p
    exact fun h => hi.ne_zero (congrFun h i)⟩
  invFun x := ⟨fun i p => (x p).val i,fun p => by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (x p).prop
    exact ⟨i,isUnit_iff_ne_zero.mpr hi⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem primitive_count [Fintype ι] [Fintype P] [Fintype k] :
    (Finset.univ.filter fun y : ι → P → k => ∀ p, ∃ i, IsUnit (y i p)).card =
      (Fintype.card k ^ Fintype.card ι - 1) ^ Fintype.card P := by
  rw [← Fintype.card_subtype, Fintype.card_congr (primitiveEquiv ι P k), Fintype.card_fun]
  have hc : Fintype.card {x : ι → k // x ≠ 0} = Fintype.card (ι → k) - 1 := by
    simp
  rw [hc,Fintype.card_fun]

end SharedLean.CM
