import Colmez.Criterion
import SharedLean.CM.Average

/-!
# What the sum over marks forgets

The cyclic quartic example of §1. The separating functional kills
the total of any subset of any finite G-set. In particular the marked
class function cannot be in the span of the totals of all CM types.
-/
noncomputable section
open scoped Classical
open Finset SharedLean.CM
namespace Colmez

variable {G : Type*} [Group G]

def inversionGap (s : G) : Functional G where
  toFun f := f s - f s⁻¹
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' a f := by simp [mul_sub]

theorem inversionGap_total [Fintype G] (s : G) {X : Type*} [Fintype X] [MulAction G X]
    (S : Set X) : inversionGap s (total S) = 0 := by
  change total S s - total S s⁻¹ = 0
  exact sub_eq_zero.mpr (congrFun (dual_total (G := G) S) s).symm

theorem inversionGap_span [Fintype G] (s : G) (c : Conjugation G) :
    Submodule.span ℂ (Set.range fun T : c.CMType => (total T.val : G → ℂ)) ≤
      LinearMap.ker (inversionGap s) := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨T, rfl⟩
  exact inversionGap_total s T.val

section Quartic
variable {H : Type*} [CommGroup H] [Fintype H] (c : Conjugation H) (s : H)

private theorem marked_comm (S : Set H) (x g : H) : marked S x g = ind S (g * x) := by
  have h : IsClass (markedRaw S x : H → ℂ) := by
    intro a b
    rw [mul_comm a, mul_inv_cancel_right]
  rw [marked, av_of_class h]
  rfl

theorem quartic_obstruction (h : s * s = c.val) (hn : Fintype.card H = 4) :
    ∃ S : c.CMType, S.val = {1, s} ∧
      marked S.val (1 : H) s = 1 ∧ marked S.val (1 : H) s⁻¹ = 0 ∧
      overlap S.val s = 1 ∧ overlap S.val s⁻¹ = 1 ∧
      marked S.val (1 : H) ∉
        Submodule.span ℂ (Set.range fun T : c.CMType => (total T.val : H → ℂ)) := by
  have hs : s ≠ 1 := by
    intro e
    exact c.nontrivial (by rw [← h, e, one_mul])
  have hi : c.val * s = s⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_assoc, h, c.sq])
  obtain ⟨T⟩ := c.type_exists
  let S := c.chooseAt (c.chooseAt T 1) s
  have h1 : (1 : H) ∈ S.val := Or.inr ⟨by rw [hi]; simpa using hs, Or.inl rfl⟩
  have h2 : s ∈ S.val := Or.inl rfl
  have he : univ.filter (· ∈ S.val) = {1, s} := by
    have ht := type_mass c S
    simp only [ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, genus, hn] at ht
    have hc : (univ.filter (· ∈ S.val)).card = 2 := by
      have hh : ((univ.filter (· ∈ S.val)).card : ℂ) = 2 := by rw [ht]; norm_num
      exact_mod_cast hh
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, h1, h2]
    · simp [hc, hs.symm]
  have hset : S.val = {1, s} := by
    ext y
    have hy := Finset.ext_iff.mp he y
    simpa using hy
  have h3 : s⁻¹ ∉ S.val := by rw [← hi, S.property]; exact not_not.mpr h2
  have h4 : c.val ∉ S.val := by simpa using (S.property 1).not.mpr (not_not.mpr h1)
  have v : marked S.val (1 : H) s = 1 := by simp [marked_comm, ind, h2]
  have w : marked S.val (1 : H) s⁻¹ = 0 := by simp [marked_comm, ind, h3]
  have ho : overlap S.val s = 1 := by
    rw [show (overlap S.val : H → ℂ) = total S.val from by
      rw [total_eq_av, av_of_class (by intro a b; rw [mul_comm a, mul_inv_cancel_right])]]
    rw [total, he, sum_pair hs.symm, Pi.add_apply, v, marked_comm, h]
    simp [ind, h4]
  refine ⟨S, hset, v, w, ho, (congrFun (dual_overlap (G := H) S.val) s).trans ho, ?_⟩
  intro hm
  have hg := LinearMap.mem_ker.mp (inversionGap_span s c hm)
  change marked S.val (1 : H) s - marked S.val (1 : H) s⁻¹ = 0 at hg
  rw [v, w, sub_zero] at hg
  exact one_ne_zero hg

end Quartic
end Colmez
