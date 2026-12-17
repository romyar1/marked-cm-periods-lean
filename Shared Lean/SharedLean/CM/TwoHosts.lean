import SharedLean.CM.Types
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Tauto

/-!
# Combining two averaged CM identities

An averaged identity over a fixed field of a subgroup `H` gives zero
on the difference between `H` and its complex conjugate. With one sign
on all types through the identity, this gives zero on every type
containing `H`. For two subgroups we may prescribe them independently
on a type containing their intersection. The two changes affect disjoint
pairs, so a sum of two zeroes includes the original type as one summand.
-/
noncomputable section
open scoped Classical ComplexOrder
namespace SharedLean.CM
variable {G : Type*} [Group G] (c : Conjugation G)

/-- The signed indicators of a stabilizer and its conjugate coset. -/
def hostDifference (H : Subgroup G) : G → ℂ :=
  ind (H : Set G) - ind {g | c.val * g ∈ H}

namespace TwoHosts
variable {H J : Subgroup G}

private theorem separates (h : c.val ∉ H) {x : G} (hx : x ∈ H) :
    c.val * x ∉ H := by
  intro hcx
  exact h (by simpa only [mul_assoc, mul_inv_cancel, mul_one] using H.mul_mem hcx (H.inv_mem hx))

/-- On any pair meeting `H`, choose the member lying in `H`. -/
def prescribe (h : c.val ∉ H) (S : c.CMType) : c.CMType :=
  ⟨{x | x ∈ H ∨ (c.val * x ∉ H ∧ x ∈ S.val)}, fun x => by
    have hd : x ∈ H → c.val * x ∉ H := separates c h
    simp only [Set.mem_ofPred_eq, c.twice, S.property]
    tauto⟩

theorem subset_prescribe (h : c.val ∉ H) (S : c.CMType) :
    (H : Set G) ⊆ (prescribe c h S).val :=
  fun _ hx => Or.inl hx

theorem pair_sum (h : c.val ∉ H) (S : c.CMType) :
    ind (prescribe c h S).val + ind (prescribe c h (c.opposite S)).val =
      1 + hostDifference c H := by
  funext x
  by_cases hx : x ∈ H
  · have hy := separates c h hx
    simp [prescribe, hostDifference, ind, hx, hy]
  by_cases hy : c.val * x ∈ H
  · simp [prescribe, hostDifference, ind, hx, hy]
  by_cases hz : x ∈ S.val <;> simp [prescribe, hostDifference, ind, Conjugation.opposite, hx, hy, hz]

/-- Flip precisely those pairs at which one of the two choices changes. -/
private def combine (S T U : c.CMType) : c.CMType :=
  ⟨{x | (x ∈ S.val ↔ (x ∈ T.val ↔ x ∈ U.val))}, fun x => by
    simp only [Set.mem_ofPred_eq, S.property, T.property, U.property]
    tauto⟩

private theorem add_prescribed (h : c.val ∉ H) (j : c.val ∉ J) (S : c.CMType)
    (hs : ∀ x, x ∈ H → x ∈ J → x ∈ S.val) :
    ind S.val + ind (combine c S (prescribe c h S) (prescribe c j S)).val =
      ind (prescribe c h S).val + ind (prescribe c j S).val := by
  let T := prescribe c h S
  let U := prescribe c j S
  funext x
  have either : (x ∈ S.val ↔ x ∈ T.val) ∨ (x ∈ S.val ↔ x ∈ U.val) := by
    have ha := hs x
    have hb := hs (c.val * x)
    rw [S.property] at hb
    simp only [T, U, prescribe, Set.mem_ofPred_eq]
    tauto
  change ind S.val x + ind (combine c S T U).val x = ind T.val x + ind U.val x
  rcases either with a | a
  · have b : x ∈ (combine c S T U).val ↔ x ∈ U.val := by
      simp only [combine, Set.mem_ofPred_eq, a]
      by_cases hx : x ∈ T.val <;> simp [hx]
    simp only [ind, b, a]
  · have b : x ∈ (combine c S T U).val ↔ x ∈ T.val := by
      simp only [combine, Set.mem_ofPred_eq, a]
      by_cases hx : x ∈ U.val <;> simp [hx]
    simp only [ind, b, a, add_comm]

variable [Fintype G] (L : (G → ℂ) →ₗ[ℂ] ℂ) (h1 : L 1 = 0)
    (hs : ∀ S : c.CMType, 1 ∈ S.val → 0 ≤ L (marked S.val (1 : G)))

include hs in
theorem indicator_nonneg (S : c.CMType) (hS : 1 ∈ S.val) :
    0 ≤ L (av (ind S.val)) := by
  have e : (markedRaw S.val (1 : G) : G → ℂ) = ind S.val := by
    funext g
    change ind S.val (g * 1) = _
    rw [mul_one]
  simpa only [marked, e] using hs S hS

include h1 hs in
theorem prescribed_zero (h : c.val ∉ H) (hz : L (av (hostDifference c H)) = 0)
    (S : c.CMType) : L (av (ind (prescribe c h S).val)) = 0 := by
  have ha (T : c.CMType) :=
    indicator_nonneg c L hs (prescribe c h T) (subset_prescribe c h T H.one_mem)
  have e := congrArg (fun u => L (av u)) (pair_sum c h S)
  simp only [map_add, av_one, h1, hz, add_zero] at e
  exact le_antisymm ((le_add_of_nonneg_right (ha (c.opposite S))).trans e.le) (ha S)

include h1 hs in
theorem intersection_zero (h : c.val ∉ H) (j : c.val ∉ J)
    (hH : L (av (hostDifference c H)) = 0) (hJ : L (av (hostDifference c J)) = 0)
    (S : c.CMType) (hS : ∀ x, x ∈ H → x ∈ J → x ∈ S.val) :
    L (av (ind S.val)) = 0 := by
  have a := hS 1 H.one_mem J.one_mem
  have b := subset_prescribe c h S H.one_mem
  have d := subset_prescribe c j S J.one_mem
  have hc : 1 ∈ (combine c S (prescribe c h S) (prescribe c j S)).val :=
    iff_of_true a (iff_of_true b d)
  have e := congrArg (fun u => L (av u)) (add_prescribed c h j S hS)
  simp only [map_add, prescribed_zero c L h1 hs h hH, prescribed_zero c L h1 hs j hJ,
    add_zero] at e
  exact le_antisymm ((le_add_of_nonneg_right (indicator_nonneg c L hs _ hc)).trans e.le)
    (indicator_nonneg c L hs S a)

end TwoHosts

variable [Fintype G] (L : (G → ℂ) →ₗ[ℂ] ℂ) (h1 : L 1 = 0)
    (hs : ∀ S : c.CMType, 1 ∈ S.val → 0 ≤ L (marked S.val (1 : G)))
    {H J : Subgroup G}

include h1 hs in
theorem twoHosts_indicator_zero (h : c.val ∉ H) (j : c.val ∉ J)
    (hH : L (av (hostDifference c H)) = 0) (hJ : L (av (hostDifference c J)) = 0)
    (S : c.CMType) (hS : ∀ x, x ∈ H → x ∈ J → x ∈ S.val) :
    L (av (ind S.val)) = 0 :=
  TwoHosts.intersection_zero c L h1 hs h j hH hJ S hS

include h1 hs in
theorem twoHosts_difference_zero (h : c.val ∉ H) (j : c.val ∉ J)
    (hH : L (av (hostDifference c H)) = 0) (hJ : L (av (hostDifference c J)) = 0)
    {U : Subgroup G} (hu : c.val ∉ U) (hle : H ⊓ J ≤ U) :
    L (av (hostDifference c U)) = 0 := by
  obtain ⟨S⟩ := c.type_exists
  have z (T : c.CMType) := twoHosts_indicator_zero c L h1 hs h j hH hJ
    (TwoHosts.prescribe c hu T) (fun _ a b => TwoHosts.subset_prescribe c hu T (hle ⟨a,b⟩))
  have e := congrArg (fun u => L (av u)) (TwoHosts.pair_sum c hu S)
  simp only [map_add, av_one, z, h1, zero_add] at e
  exact e.symm

end SharedLean.CM
