import SharedLean.CM.Types

/-! Overlaps and marked functions for arbitrary permutation actions. This
includes CM types for subfields of a common Galois closure. -/

noncomputable section
open scoped Classical
open Finset
namespace SharedLean.CM
variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- An equivariant restriction of embeddings preserves the raw indicator
of an induced type (the first assertion of Corollary 2.3). -/
theorem markedRaw_preimage (π : Y → X) (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    (S : Set X) (τ : Y) :
    (markedRaw (π ⁻¹' S) τ : G → ℂ) = markedRaw S (π τ) := by
  funext g
  by_cases h : g • π τ ∈ S <;> simp [markedRaw, ind, hπ, h]

variable [Fintype G]

theorem marked_preimage (π : Y → X) (hπ : ∀ (g : G) y, π (g • y) = g • π y)
    (S : Set X) (τ : Y) :
    (marked (π ⁻¹' S) τ : G → ℂ) = marked S (π τ) :=
  congrArg av (markedRaw_preimage π hπ S τ)

variable [Fintype X]

/-- Intersection number counted with the source embedding first. -/
def overlap (S : Set X) (g : G) : ℂ := ∑ x : X, ind S x * ind S (g • x)

omit [Fintype G] in
theorem overlap_count (S : Set X) (g : G) :
    overlap S g = ((univ.filter fun x => x ∈ S ∧ g • x ∈ S).card : ℂ) := by
  simp only [overlap, ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [ind, h]

omit [Fintype G] in
theorem dual_overlap (S : Set X) : dual (overlap S : G → ℂ) = overlap S := by
  funext g
  change (∑ x, ind S x * ind S (g⁻¹ • x)) = ∑ x, ind S x * ind S (g • x)
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (by intro x; simp [mul_comm])

theorem total_eq_av (S : Set X) : (total S : G → ℂ) = av (overlap S) := by
  unfold total marked
  rw [← map_sum]
  congr 1
  funext g
  rw [Finset.sum_apply, sum_filter, overlap]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [ind, markedRaw, h]

theorem dual_total (S : Set X) : dual (total S : G → ℂ) = total S := by
  rw [total_eq_av, ← av_dual, dual_overlap]

theorem total_class (S : Set X) : IsClass (total S : G → ℂ) := by
  rw [total_eq_av]
  exact av_class _

/-- The overlap plus its conjugate is the size of the type. -/
theorem total_balanced (c : Conjugation G) (S : Set X)
    (hS : ∀ x, c.val • x ∈ S ↔ x ∉ S) : c.Balanced (total S) := by
  rw [total_eq_av]
  apply Conjugation.Balanced.av
  refine ⟨∑ x : X, ind S x, fun g => ?_⟩
  rw [overlap, overlap, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_smul, ← mul_add]
  by_cases h : g • x ∈ S <;> simp [ind, hS, h]

end SharedLean.CM
