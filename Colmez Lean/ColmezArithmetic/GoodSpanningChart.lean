import ColmezArithmetic.GoodLatticeRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# A spanning family of residual smooth tangent vectors is a base change
-/

noncomputable section
namespace Colmez.Local.Good

open Module TensorProduct
open scoped TensorProduct Classical

variable {k l V T : Type} [Field k] [Field l] [Algebra k l]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Fintype T]

theorem baseChange_of_span (g : V →ₗ[k] (T → l))
    (hs : Submodule.span l (Set.range g) = ⊤) (hd : finrank k V ≤ Fintype.card T) :
    IsBaseChange l g := by
  have hb := TensorProduct.isBaseChange k V l
  let G := hb.lift g
  have hr : Submodule.span l (Set.range g) ≤ LinearMap.range G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact ⟨_,hb.lift_eq g v⟩
  have hsur : Function.Surjective G :=
    LinearMap.range_eq_top.mp (eq_top_iff.mpr (hs ▸ hr))
  have he : finrank l (l ⊗[k] V) ≤ finrank l (T → l) := by
    rw [finrank_baseChange]
    simpa [Module.finrank_pi_fintype] using hd
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (he.antisymm (LinearMap.finrank_le_finrank_of_surjective hsur))).mpr hsur
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective G ⟨hi,hsur⟩) (fun v => hb.lift_eq g v)

end Colmez.Local.Good
