import ColmezArithmetic.SeparationTateDyadic

/-!
# Normalizing a finite idele by strong approximation

Approximate the prescribed dyadic norm solution after division
by the original finite idele. Approximation at the remaining
places simultaneously clears all other denominators.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {F : Type} [Field F] [CMType F]

theorem approximate_idele (u : (𝔸f F)ˣ) (w : Ô F) :
    ∃ (r : F) (y : Ô F), r ≠ 0 ∧ algebraMap F (𝔸f F) r * u.val = w.val + 4 * y.val := by
  let b := algebraMap F (𝔸f F) (4 : F)⁻¹
  have hb : b * 4 = 1 := by
    change algebraMap F (𝔸f F) (4 : F)⁻¹ * 4 = 1
    rw [← map_ofNat (algebraMap F (𝔸f F)) 4,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  let A := {x : 𝔸f F | b * (x * u.val - w.val) ∈ Ô F}
  have ho : IsOpen A := isOpen_Ô.preimage (by fun_prop)
  have hn : (({0}ᶜ : Set (𝔸f F)) ∩ A).Nonempty := by
    by_cases hw : w.val * u⁻¹.val = 0
    · refine ⟨(w.val + 4) * u⁻¹.val,?_,?_⟩
      · change (w.val + 4) * u⁻¹.val ≠ 0
        intro h
        have he : (4 : 𝔸f F) * u⁻¹.val = 0 := by rwa [add_mul,hw,zero_add] at h
        exact one_ne_zero (by rw [← hb,← mul_one (b*4),← u.inv_mul, mul_assoc,← mul_assoc 4,
          he,zero_mul,mul_zero])
      · change b * ((w.val + 4) * u⁻¹.val * u.val - w.val) ∈ Ô F
        rw [mul_assoc,u.inv_mul,mul_one,add_sub_cancel_left,hb]
        exact one_mem _
    · refine ⟨w.val * u⁻¹.val,hw,?_⟩
      change b * (w.val * u⁻¹.val * u.val - w.val) ∈ Ô F
      rw [mul_assoc,u.inv_mul,mul_one,sub_self,mul_zero]
      exact zero_mem _
  obtain ⟨r,hr,h⟩ := denseRange_algebraMap_finAdele.exists_mem_open
    (isOpen_compl_singleton.inter ho) hn
  refine ⟨r,⟨_,h⟩,fun hz => hr (by simp [hz]),?_⟩
  change algebraMap F (𝔸f F) r * u.val =
    w.val + 4 * (b * (algebraMap F (𝔸f F) r * u.val - w.val))
  rw [← mul_assoc,mul_comm 4,hb,one_mul,add_sub_cancel]

variable {K : Type} [Field K] [CMType K]

theorem normalized_idele (d : BottomData K F) (σ : ℂ ≃+* ℂ) (u : (𝔸f F)ˣ) :
    ∃ (r : F) (v y : Ô F), r ≠ 0 ∧ algebraMap F (𝔸f F) r * u.val = v.val ∧
      v * star v = (cyclotomic F σ).val + 4 * y := by
  obtain ⟨w,z,hz⟩ := norm_mod_four σ d
  obtain ⟨r,b,hr,hb⟩ := approximate_idele u w
  refine ⟨r,w + 4*b,z + w * star b + b * star w + 4 * b * star b,hr,hb,?_⟩
  rw [star_add,star_mul',star_ofNat]
  linear_combination hz

end Colmez.Vacuum
