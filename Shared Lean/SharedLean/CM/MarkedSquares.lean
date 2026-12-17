import SharedLean.CM.Types

/-!
# Linear interpolation from pairs of marked types

The types through one mark form a cube. A function whose values agree on
equal sums of two averaged indicators is the restriction of a linear
functional on the whole space of class functions. We first interpolate
on raw indicators by inserting one sign at a time, and then average.
-/
noncomputable section
open scoped Classical
open Finset
namespace SharedLean.CM.Conjugation
variable {G : Type*} [Group G] [Fintype G] (c : Conjugation G) (w : c.CMType → ℂ)

def Squares : Prop :=
  ∀ (S T U V : c.CMType), 1 ∈ S.val → 1 ∈ T.val → 1 ∈ U.val → 1 ∈ V.val →
    av (ind S.val) + av (ind T.val) = av (ind U.val) + av (ind V.val) →
      w S + w T = w U + w V

omit [Fintype G] in
private theorem chosen_eq {T : c.CMType} {g : G} (h : g ∈ T.val) : c.chooseAt T g = T := by
  ext x
  have he := (T.property g).not.mpr (not_not.mpr h)
  change x = g ∨ x ≠ c.val * g ∧ x ∈ T.val ↔ x ∈ T.val
  exact ⟨fun e => e.elim (fun e => e.symm ▸ h) And.right,
    fun hx => Or.inr ⟨fun hg => he (hg ▸ hx),hx⟩⟩

private def affine (T : c.CMType) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := f 1 * w T + ∑ g : G, f g * (w (c.chooseAt T g) - w T)
  map_add' f g := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    ring
  map_smul' a f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc,mul_sum]

private theorem affine_base (T : c.CMType) (ht : 1 ∈ T.val) :
    c.affine w T (ind T.val) = w T := by
  change ind T.val 1 * w T + ∑ g : G, ind T.val g * (w (c.chooseAt T g) - w T) = _
  have h (g : G) : ind T.val g * (w (c.chooseAt T g) - w T) = 0 := by
    by_cases h : g ∈ T.val
    · rw [c.chosen_eq h,sub_self,mul_zero]
    simp [ind,h]
  simp only [h,sum_const_zero,add_zero,show ind T.val 1 = 1 by simp [ind,ht],one_mul]

private theorem affine_adjacent (T : c.CMType) (g : G) (ht : 1 ∈ (c.chooseAt T g).val) :
    c.affine w T (ind (c.chooseAt T g).val) = w (c.chooseAt T g) := by
  change ind (c.chooseAt T g).val 1 * w T +
    ∑ x : G, ind (c.chooseAt T g).val x * (w (c.chooseAt T x) - w T) = _
  rw [sum_eq_single g]
  · have hg : g ∈ (c.chooseAt T g).val := Or.inl rfl
    simp [ind,ht,hg]
  · intro x _ hx
    by_cases he : x ∈ T.val
    · rw [c.chosen_eq he,sub_self,mul_zero]
    simp [ind,chooseAt,hx,he]
  · simp

omit [Fintype G] in
private theorem swap (S T : c.CMType) {g : G} (hs : g ∈ S.val) (ht : g ∉ T.val) :
    ind S.val + ind T.val = ind (c.chooseAt S (c.val * g)).val + ind (c.chooseAt T g).val := by
  funext y
  have hs' : c.val * g ∉ S.val := fun h => (S.property g).mp h hs
  have ht' : c.val * g ∈ T.val := (T.property g).mpr ht
  by_cases hg : y = g
  · subst y
    simp [ind,chooseAt,hs,ht,Ne.symm (c.moves g)]
  by_cases hy : y = c.val * g
  · subst y
    simp [ind,chooseAt,hs',ht',c.nontrivial]
  simp [ind,chooseAt,hg,hy]

private theorem affine_all (h : c.Squares w) (T : c.CMType) (ht : 1 ∈ T.val)
    (s : Finset G) (S : c.CMType) (hs : 1 ∈ S.val)
    (e : ∀ x ∈ S.val, x ∉ T.val → x ∈ s) : c.affine w T (ind S.val) = w S := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have sub (x) (hx : x ∈ S.val) : x ∈ T.val := by
      by_contra hn
      exact notMem_empty _ (e x hx hn)
    have he : S = T := by
      ext x
      exact ⟨sub x,fun hx => by
        by_contra hn
        exact (T.property x).mp (sub _ ((S.property x).mpr hn)) hx⟩
    rw [he,c.affine_base w T ht]
  | @insert g s _ ih =>
    by_cases hv : g ∈ S.val ∧ g ∉ T.val
    · have hg : 1 ≠ g := fun he => hv.2 (he ▸ ht)
      have hc : 1 ≠ c.val * g := by
        intro he
        exact (S.property g).mp (he ▸ hs) hv.1
      have ha : 1 ∈ (c.chooseAt S (c.val * g)).val := Or.inr ⟨by rw [c.twice]; exact hg,hs⟩
      have hb : 1 ∈ (c.chooseAt T g).val := Or.inr ⟨hc,ht⟩
      have hf := c.swap S T hv.1 hv.2
      have hw := h S T _ _ hs ht ha hb (by rw [← map_add,← map_add,hf])
      have hv' : c.affine w T (ind (c.chooseAt S (c.val * g)).val) =
          w (c.chooseAt S (c.val * g)) := by
        apply ih _ ha
        intro x hx hxt
        change x = c.val * g ∨ x ≠ c.val * (c.val * g) ∧ x ∈ S.val at hx
        rw [c.twice] at hx
        rcases hx with rfl | ⟨hn,hx⟩
        · exact (hxt ((T.property g).mpr hv.2)).elim
        exact (mem_insert.mp (e _ hx hxt)).resolve_left hn
      have hp := congrArg (c.affine w T) hf
      rw [map_add,map_add,hv',c.affine_base w T ht,c.affine_adjacent w T g hb,← hw] at hp
      exact add_right_cancel hp
    · refine ih S hs fun x hx hxt => (mem_insert.mp (e x hx hxt)).resolve_left ?_
      rintro rfl
      exact hv ⟨hx,hxt⟩

private def conjugated (S : c.CMType) (g : G) : c.CMType :=
  ⟨{x | g * x * g⁻¹ ∈ S.val},fun x => by
    change g * (c.val * x) * g⁻¹ ∈ S.val ↔ g * x * g⁻¹ ∉ S.val
    rw [← mul_assoc,c.central g,mul_assoc,mul_assoc,S.property,mul_assoc g]⟩

private theorem conjugated_av (S : c.CMType) (g : G) :
    av (ind (c.conjugated S g).val) = av (ind S.val) := by
  funext x
  rw [av_apply,av_apply]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro y
  change ind S.val (g * (y * x * y⁻¹) * g⁻¹) = ind S.val (g * y * x * (g * y)⁻¹)
  simp [mul_assoc]

theorem Squares.interpolate (h : c.Squares w) :
    ∃ P : (G → ℂ) →ₗ[ℂ] ℂ, ∀ S : c.CMType, 1 ∈ S.val → P (av (ind S.val)) = w S := by
  obtain ⟨T⟩ := c.type_exists
  let U := c.chooseAt T 1
  have hu : 1 ∈ U.val := Or.inl rfl
  let P := c.affine w U
  refine ⟨P,?_⟩
  intro S hs
  have he (g : G) : P (ind (c.conjugated S g).val) = w S := by
    have hg : 1 ∈ (c.conjugated S g).val := by
      change g * 1 * g⁻¹ ∈ S.val
      simpa using hs
    have eq := h (c.conjugated S g) S S S hg hs hs hs (by rw [c.conjugated_av])
    exact (c.affine_all w h U hu univ _ hg (fun _ _ _ => mem_univ _)).trans (add_right_cancel eq)
  have av_eq : av (ind S.val) = (Fintype.card G : ℂ)⁻¹ •
      ∑ g : G, ind (c.conjugated S g).val := by
    funext x
    rw [av_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rfl
  rw [av_eq,map_smul,map_sum]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

end SharedLean.CM.Conjugation
