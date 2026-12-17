import ColmezArithmetic.DifferenceWeight
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Induction and the logarithmic conductor

After the finite-place sum is rewritten as a pairing, Frobenius
reciprocity applies to the logarithms of the difference ideals.
-/
noncomputable section
open SharedLean.CM NumberField Finset Module TauCeti
open scoped Classical
namespace Colmez
variable {G : Type*} [Group G] [Fintype G] {H : Subgroup G}

theorem weight_reciprocity {χ : H → ℂ} (hχ : IsClass χ) {w : G → ℂ} (hw : IsClass w) :
    ∑ g : G, H.indClassFun χ g * w g =
      (H.index : ℂ) * ∑ i : H, χ i * w i.val := by
  let f : ClassFunction ℂ H := ⟨χ, ClassFunction.mem_iff.mpr fun y x => hχ x y⟩
  let t : ClassFunction ℂ G := ⟨fun y => w y⁻¹, ClassFunction.mem_iff.mpr (by
    intro y x
    simpa [mul_assoc] using hw x y⁻¹)⟩
  have hu : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast (Nat.card_pos (α := G)).ne')
  have hs : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have he := frobenius_reciprocity_classFunction hu f t
  simp only [f, t, inv_inv] at he
  have he' := congrArg ((Nat.card G : ℂ) * ·) he
  rw [mul_inv_cancel_left₀ hu.ne_zero, ← H.index_mul_card, Nat.cast_mul, mul_assoc,
    mul_inv_cancel_left₀ hs] at he'
  exact he'

theorem degree_ind_class (H : Subgroup G) (χ : H → ℂ) :
    H.indClassFun χ 1 = (H.index : ℂ) * χ 1 := by
  let := Fintype.ofFinite (G ⧸ H)
  rw [Subgroup.indClassFun_apply]
  have h (h1 : (1 : G) ∈ H) : χ ⟨1,h1⟩ = χ 1 := rfl
  simp [h, Subgroup.index, Nat.card_eq_fintype_card]

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
local notation "A" => (K ≃ₐ[ℚ] K)

theorem conductor_differences (u : A → ℂ) :
    conductor K u = ∑ g : A, (u 1 - u g) * differenceWeight K g := by
  let := integer_aut_faithful K
  let f (g : A) := u 1 - u g
  have he (P : Ideal (𝓞 K)) (hP : P ∈ differentSupport K) :
      (Fintype.card (P.inertia A) : ℂ) * localArtin A P u =
        ∑ g : A, (multiplicity P (conjugateDifference g (𝓞 K)) : ℂ) * f g := by
    rw [localArtin, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel_left₀
      (by exact_mod_cast Fintype.card_ne_zero)]
    exact weighted_breaks (prime_of_mem_differentSupport hP) f (sub_self _)
  rw [conductor_apply, differentSum]
  simp only [sum_congr rfl (fun P hP => congrArg
    (fun z : ℂ => z * Real.log (P.absNorm : ℝ) / finrank ℚ K) (he P hP))]
  simp only [sum_mul, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : g = 1
  · simp [hg,f]
  have hle : differentIdeal ℤ (𝓞 K) ≤ conjugateDifference g (𝓞 K) := by
    rw [absolute_product, ← Ideal.dvd_iff_le]
    exact dvd_prod_of_mem _ (mem_erase.mpr ⟨hg,mem_univ g⟩)
  rw [differenceWeight, ← differentSum_ideal hle, differentSum, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  unfold f
  ring

end Colmez
