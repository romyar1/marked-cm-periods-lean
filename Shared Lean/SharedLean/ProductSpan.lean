import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Products with coefficients in a subring

The span of products with prescribed factors is stable under adjoining a
new factor in the span of an allowed set. The expansion returns finite
support without requiring any of the individual sets to be finite.
-/
noncomputable section
open Submodule
namespace SharedLean
variable {R : Type*} [CommRing R] (O : Subring R) (A : ℕ → Set R)

def productSpan (n : ℕ) : Submodule O R :=
  span O (Set.range fun v : ∀ i : Fin n, A i => ∏ i, (v i : R))

namespace productSpan
variable {O A} {n : ℕ} {x y : R}

theorem base (A : ℕ → Set R) (hx : x ∈ O) : x ∈ productSpan O A 0 := by
  have h : (1 : R) ∈ productSpan O A 0 :=
    subset_span ⟨fun i => Fin.elim0 i,by simp⟩
  simpa only [Subring.smul_def,smul_eq_mul,mul_one] using (productSpan O A 0).smul_mem (⟨x,hx⟩ : O) h

theorem step (hx : x ∈ productSpan O A n) (hy : y ∈ A n) :
    x * y ∈ productSpan O A (n+1) := by
  induction hx using span_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    refine subset_span ⟨Fin.snoc (α := fun i : Fin (n+1) => A i) v ⟨y,hy⟩,?_⟩
    dsimp only
    rw [Fin.prod_univ_castSucc]
    simp
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul a _ _ hu => rw [smul_mul_assoc]; exact smul_mem _ a hu

theorem step_span (hx : x ∈ productSpan O A n) (hy : y ∈ span O (A n)) :
    x * y ∈ productSpan O A (n+1) := by
  induction hy using span_induction with
  | mem _ hz => exact step hx hz
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul a _ _ hu => rw [mul_smul_comm]; exact smul_mem _ a hu

theorem expansion (hx : x ∈ productSpan O A n) :
    ∃ (s : Finset (∀ i : Fin n, A i)) (c : (∀ i : Fin n, A i) → O),
      x = ∑ v ∈ s, (c v : R) * ∏ i, (v i : R) := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  exact ⟨c.support,c,hc.symm⟩

end productSpan
end SharedLean
