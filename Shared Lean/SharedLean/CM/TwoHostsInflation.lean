import SharedLean.CM.TwoHosts
import SharedLean.CM.Inflation
import SharedLean.CM.Average

/-!
# Descent of the two averaged identities to a quotient

The quotient need only kill the intersection of the two stabilizers.
The sign argument takes place upstairs. No sign or averaged hypothesis
is needed on the quotient, and there is no inversion symmetry hypothesis.
-/
noncomputable section
open scoped Classical ComplexOrder
open Finset
namespace SharedLean.CM
variable {G Q : Type*} [Group G] [Group Q] (c : Conjugation G) (d : Conjugation Q)
    (π : G →* Q) (hc : π c.val = d.val)

namespace TwoHosts

include hc in
def preimage (S : d.CMType) : c.CMType :=
  ⟨π ⁻¹' S.val, fun x => by
    change π (c.val * x) ∈ S.val ↔ π x ∉ S.val
    rw [map_mul, hc, S.property]⟩

private theorem change (S : d.CMType) (x : Q) :
    ind (d.chooseAt S x).val - ind (d.chooseAt S (d.val * x)).val =
      ind {x} - ind {d.val * x} := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [Conjugation.chooseAt, ind, Ne.symm (d.moves x)]
  by_cases he : y = d.val * x
  · subst y
    simp [Conjugation.chooseAt, ind]
  simp [Conjugation.chooseAt, ind, hy, he]

theorem span [Fintype Q] (P : (Q → ℂ) →ₗ[ℂ] ℂ) (hP : P 1 = 0)
    (hz : ∀ S : d.CMType, 1 ∈ S.val → P (ind S.val) = 0)
    {u : Q → ℂ} (hu : d.Balanced u) : P u = 0 := by
  have all (S : d.CMType) : P (ind S.val) = 0 := by
    by_cases h : 1 ∈ S.val
    · exact hz S h
    have he : ind (d.opposite S).val = 1 - ind S.val := by
      funext x
      by_cases hx : x ∈ S.val <;> simp [Conjugation.opposite, ind, hx]
    simpa [he, hP] using hz (d.opposite S) h
  obtain ⟨S⟩ := d.type_exists
  have pair (x : Q) : P (ind {x}) = P (ind {d.val * x}) := by
    rw [← sub_eq_zero, ← map_sub, ← change d S x, map_sub, all, all, sub_self]
  have expand (v : Q → ℂ) : P v = ∑ x : Q, v x * P (ind {x}) := by
    have e : v = ∑ x : Q, v x • ind ({x} : Set Q) := by
      funext x
      simp [ind]
    calc
      _ = P (∑ x : Q, v x • ind ({x} : Set Q)) := congrArg P e
      _ = _ := by simp [map_sum]
  have h : P u = P (fun x => u (d.val * x)) := by
    rw [expand, expand (fun x => u (d.val * x))]
    exact Fintype.sum_equiv (Equiv.mulLeft d.val) _ _ (by intro x; simp [← pair x])
  obtain ⟨k, hk⟩ := hu
  have e : u + (fun x => u (d.val * x)) = k • (1 : Q → ℂ) := by
    funext x
    simp [hk]
  apply add_self_eq_zero.mp
  calc
    _ = P (u + (fun x => u (d.val * x))) := by rw [map_add, ← h]
    _ = 0 := by rw [e, map_smul, hP, smul_zero]

end TwoHosts

variable [Fintype G] (L : (G → ℂ) →ₗ[ℂ] ℂ) (h1 : L 1 = 0)
    (hs : ∀ S : c.CMType, 1 ∈ S.val → 0 ≤ L (marked S.val (1 : G)))
    {H J : Subgroup G} (h : c.val ∉ H) (j : c.val ∉ J)
    (hH : L (av (hostDifference c H)) = 0) (hJ : L (av (hostDifference c J)) = 0)
    (hle : H ⊓ J ≤ π.ker)

include hc h1 hs h j hH hJ hle in
theorem twoHosts_inflated_indicator_zero (S : d.CMType) (hS : 1 ∈ S.val) :
    L (av (ind S.val ∘ π)) = 0 := by
  let T := TwoHosts.preimage c d π hc S
  have he : ind S.val ∘ π = ind T.val := by
    funext x
    by_cases hx : π x ∈ S.val <;> simp [T, TwoHosts.preimage, ind, hx]
  rw [he]
  apply twoHosts_indicator_zero c L h1 hs h j hH hJ
  intro g hg hj
  change π g ∈ S.val
  have eq : π g = 1 := hle ⟨hg, hj⟩
  rwa [eq]

variable [Fintype Q]

include hc h1 hs h j hH hJ hle in
theorem twoHosts_balanced_zero {u : Q → ℂ} (hu : d.Balanced u) :
    L (av (u ∘ π)) = 0 := by
  let pull : (Q → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun v => v ∘ π
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (L.comp av).comp pull
  have hP : P 1 = 0 := by
    change L (av (1 : G → ℂ)) = 0
    rw [av_one, h1]
  exact TwoHosts.span d P hP (twoHosts_inflated_indicator_zero c d π hc L h1 hs h j hH hJ hle) hu

include hc h1 hs h j hH hJ hle in
theorem twoHosts_class_zero {u : Q → ℂ} (hu : IsClass u) (hb : d.Balanced u) :
    L (u ∘ π) = 0 := by
  have ht : IsClass (u ∘ π) := by
    intro s g
    simp only [Function.comp_apply, map_mul, map_inv, hu (π s) (π g)]
  rw [← av_of_class ht]
  exact twoHosts_balanced_zero c d π hc L h1 hs h j hH hJ hle hb

include hc h1 hs h j hH hJ hle in
theorem twoHosts_quadratic_zero : L (quadraticInd d ∘ π) = 0 := by
  apply twoHosts_class_zero c d π hc L h1 hs h j hH hJ hle (quadraticInd_class d)
  refine ⟨0, fun x => ?_⟩
  have e : d.val * x = 1 ↔ x = d.val := by
    constructor
    · intro a
      simpa only [d.twice, mul_one] using congrArg (d.val * ·) a
    · rintro rfl
      exact d.sq
  have f : d.val * x = d.val ↔ x = 1 := by
    exact ⟨fun h => mul_left_cancel (h.trans (mul_one d.val).symm), fun h => by rw [h, mul_one]⟩
  simp only [quadraticInd, Pi.smul_apply, Pi.sub_apply, ind, Set.mem_singleton_iff, e, f,
    smul_eq_mul]
  ring

end SharedLean.CM
