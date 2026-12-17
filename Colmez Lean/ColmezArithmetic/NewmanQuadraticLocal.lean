import ColmezArithmetic.NewmanQuadratic

/-!
# The local conductor of the induced quadratic character

For a ramification subgroup H, the unsummed contribution is g times
the sum of |H| − 1 and the indicator that conjugation belongs to H.
The indicator is precisely the corresponding term of Hilbert's formula
for the relative quadratic extension.
-/

noncomputable section
open Finset NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez
variable {G : Type*} [Group G] [Fintype G] (c : Conjugation G)

def conjugationTerm (H : Subgroup G) : ℕ := if c.val ∈ H then 1 else 0

private theorem sum_subgroup_point (H : Subgroup G) (x : G) :
    (∑ h : H, ind {x} h.val) = if x ∈ H then 1 else 0 := by
  by_cases hx : x ∈ H
  · rw [ite_eq_left hx, sum_eq_single (⟨x, hx⟩ : H)]
    · simp [ind]
    · intro h _ hne
      have he : h.val ≠ x := fun e => hne (Subtype.ext e)
      simp [ind, he]
    · simp
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun h _ => by
      have he : h.val ≠ x := fun e => hx (e ▸ h.property)
      simp [ind, he]

theorem quadraticInd_subgroup_sum (H : Subgroup G) :
    (∑ h : H, (quadraticInd c 1 - quadraticInd c h.val)) =
      genus G * (((Nat.card H - 1 : ℕ) : ℂ) + conjugationTerm c H) := by
  have h1 : quadraticInd c 1 = genus G := by simp [quadraticInd, ind, Ne.symm c.nontrivial]
  rw [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, conjugationTerm,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.card_eq_fintype_card]
  simp only [quadraticInd, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← mul_sum, sum_sub_distrib,
    sum_subgroup_point, Subgroup.one_mem, ite_true, Nat.cast_one, Nat.cast_ite, Nat.cast_zero]
  ring

variable {R : Type*} [CommRing R] [MulSemiringAction G R]

theorem localArtin_quadraticInd (P : Ideal R) :
    (Fintype.card (P.inertia G) : ℂ) * localArtin G P (quadraticInd c) =
      genus G * (((∑ j ∈ range (ramificationCutoff G P),
        (Nat.card (lowerGroup G P j) - 1) : ℕ) : ℂ) +
        ((∑ j ∈ range (ramificationCutoff G P), conjugationTerm c (lowerGroup G P j) : ℕ) : ℂ)) := by
  have hn : (Fintype.card (P.inertia G) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [localArtin, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel_left₀ hn,
    quadraticInd_subgroup_sum, ← mul_sum, sum_add_distrib, Nat.cast_sum]

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]
local notation "F" => maximalRealSubfield K

private theorem relative_card : Nat.card (K ≃ₐ[F] K) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

/-- Restricting the entire lower filtration to the order-two relative group. -/
theorem relative_lower_card (P : Ideal (𝓞 K)) (j : ℕ) :
    Nat.card (lowerGroup (K ≃ₐ[F] K) P j) - 1 =
      conjugationTerm (conjugation K) (lowerGroup (K ≃ₐ[ℚ] K) P j) := by
  let H := lowerGroup (K ≃ₐ[F] K) P j
  have hiff : (conjugation K).val ∈ lowerGroup (K ≃ₐ[ℚ] K) P j ↔
      IsCMField.complexConj K ∈ H := by
    rfl
  have hu := (Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).mp (relative_card K)
  unfold conjugationTerm
  rw [hiff]
  change Nat.card H - 1 = _
  split
  · rename_i h
    have he : H = ⊤ := by
      apply top_unique
      intro g _
      by_cases hg : g = 1
      · rw [hg]; exact H.one_mem
      · rw [hu.unique hg (IsCMField.complexConj_ne_one K)]
        exact h
    rw [he, Nat.card_congr Subgroup.topEquiv.toEquiv, relative_card]
  · rename_i h
    have he : H = ⊥ := by
      apply eq_bot_iff.mpr
      intro g hg
      rw [Subgroup.mem_bot]
      by_contra hne
      apply h
      rwa [← hu.unique hne (IsCMField.complexConj_ne_one K)]
    simp [he]

end Colmez
