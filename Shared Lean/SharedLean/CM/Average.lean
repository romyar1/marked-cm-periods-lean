import SharedLean.CM.Overlap
import Mathlib.Tactic.LinearCombination

/-! The average of the overlap function of a CM type. The two exceptional
elements are handled separately. For the others an involution reverses the
choice at the image of a given mark without changing the mark. -/

noncomputable section
open scoped Classical
open Finset
namespace SharedLean.CM
variable {G : Type*} [Group G] (c : Conjugation G)

def flipAt (x : G) (S : c.CMType) : c.CMType :=
  ⟨{y | if y = x ∨ y = c.val * x then y ∉ S.val else y ∈ S.val}, fun y => by
    have a : c.val * y = x ↔ y = c.val * x :=
      ⟨fun e => by rw [← e, c.twice], fun e => by rw [e, c.twice]⟩
    have b : c.val * y = c.val * x ↔ y = x := mul_right_inj _
    simp only [Set.mem_ofPred_eq, a, b, S.property, or_comm (a := y = c.val * x)]
    split <;> simp⟩

theorem flipAt_twice (x : G) : Function.Involutive (flipAt c x) := by
  intro S
  apply Subtype.ext
  ext y
  by_cases h : y = x ∨ y = c.val * x <;> simp [flipAt, h]

variable [Fintype G]

/-- Half the group order. -/
def genus (G : Type*) [Fintype G] : ℂ := (Fintype.card G : ℂ) / 2

theorem type_mass (S : c.CMType) : ∑ x, ind S.val x = genus G := by
  have h : ∑ x, ind S.val x = ∑ x, ind S.val (c.val * x) :=
    (Fintype.sum_equiv (Equiv.mulLeft c.val) _ _ (fun _ => rfl)).symm
  rw [genus, eq_div_iff two_ne_zero, mul_two]
  calc
    _ = ∑ x, (ind S.val x + ind S.val (c.val * x)) := by rw [sum_add_distrib, ← h]
    _ = _ := by simp [c.type_pair]

theorem pair_sum (g : G) (h1 : g ≠ 1) (hc : g ≠ c.val) (x : G) :
    (∑ S : c.CMType, ind S.val x * ind S.val (g * x)) +
    (∑ S : c.CMType, ind S.val x * ind S.val (g * x)) =
    ∑ S : c.CMType, ind S.val x := by
  let e := (flipAt_twice c (g * x)).toPerm
  have hx : x ≠ g * x := fun h => h1 (mul_right_cancel (h.symm.trans (one_mul x).symm))
  have hy : x ≠ c.val * (g * x) := by
    intro h
    have t : c.val * x = g * x := by simpa only [c.twice] using congrArg (c.val * ·) h
    exact hc (mul_right_cancel t.symm)
  let f := fun S : c.CMType => ind S.val x * ind S.val (g * x)
  have reindex : ∑ S, f S = ∑ S, f (e S) :=
    (Fintype.sum_equiv e _ f (fun _ => rfl)).symm
  calc
    _ = ∑ S, (f S + f (e S)) := by rw [sum_add_distrib, ← reindex]
    _ = _ := by
      refine sum_congr rfl fun S _ => ?_
      change f S + f (flipAt c (g * x) S) = _
      by_cases h : g * x ∈ S.val <;> simp [f, ind, flipAt, hx, hy, h]

/-- The quadratic character of the central order-two subgroup, induced
to the whole group. It is supported at 1 and c, with values g and −g. -/
def quadraticInd : G → ℂ := genus G • (ind {1} - ind {c.val})

theorem quadraticInd_class : IsClass (quadraticInd c) := by
  intro s g
  have h (a : G) (ha : s * a = a * s) : s * g * s⁻¹ = a ↔ g = a := by
    rw [mul_inv_eq_iff_eq_mul, ← ha, mul_right_inj]
  simp only [quadraticInd, Pi.smul_apply, Pi.sub_apply, ind, Set.mem_singleton_iff,
    h _ (c.central s), h 1 (by simp)]

/-- The average of A is (g + ξ)/2, with the number of types cleared. -/
theorem sum_overlap :
    (∑ S : c.CMType, (overlap S.val : G → ℂ)) =
      ((Fintype.card c.CMType : ℂ) / 2) • (genus G • (1 : G → ℂ) + quadraticInd c) := by
  funext g
  rw [Finset.sum_apply]
  by_cases h1 : g = 1
  · subst g
    have hS (S : c.CMType) : overlap S.val (1 : G) = genus G := by
      rw [← type_mass c S, overlap]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x ∈ S.val <;> simp [ind, h]
    simp [hS, quadraticInd, ind, Ne.symm c.nontrivial, nsmul_eq_mul]
    ring
  by_cases hc : g = c.val
  · subst g
    have hS (S : c.CMType) : overlap S.val c.val = 0 := by
      refine sum_eq_zero fun x _ => ?_
      by_cases h : x ∈ S.val <;> simp [ind, h, S.property]
    simp [hS, quadraticInd, ind, c.nontrivial]
  have h : (∑ S : c.CMType, overlap S.val g) + (∑ S : c.CMType, overlap S.val g) =
      (Fintype.card c.CMType : ℂ) * genus G := by
    simp only [overlap, smul_eq_mul]
    rw [sum_comm, ← sum_add_distrib]
    simp only [pair_sum c g h1 hc]
    rw [sum_comm]
    simp [type_mass, nsmul_eq_mul]
  simp [quadraticInd, ind, h1, hc]
  linear_combination h / 2

theorem sum_total :
    (∑ S : c.CMType, (total S.val : G → ℂ)) =
      ((Fintype.card c.CMType : ℂ) / 2) • (genus G • (1 : G → ℂ) + quadraticInd c) := by
  simp only [total_eq_av, ← map_sum, sum_overlap, map_smul, map_add,
    av_one, av_of_class (quadraticInd_class c)]

end SharedLean.CM
