import ColmezArithmetic.SeparationWeilKernel

/-!
# Detecting exact division orders with the finite Weil pairing

A generator killed by the level has no extra annihilators if pairing
against its integral CM multiples gives the standard finite character.
Self-duality is used only on integral finite adèles.
-/
noncomputable section
open New New.stdLattice NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Vacuum.WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ}

theorem address_integral_of_pairing (hN : N ≠ 0) {x : Unit → 𝔸f E}
    (hx : N • x ∈ stdLattice E Unit)
    (test : ∀ b : 𝓞 E, selfDualAddChar E
      (star ((b : E) • divisionAddress E N) ⬝ᵥ (N • x)) = 1) :
    x ∈ stdLattice E Unit := by
  apply mem_stdLattice_iff_selfDualAddChar.mpr
  intro y hy
  let z := (N : E)⁻¹ • y
  have hz : N • z = y := by
    rw [← Nat.cast_smul_eq_nsmul E]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN) _
  obtain ⟨b,w,hw,he⟩ := address_scalar (x := z) hN (hz.symm ▸ hy)
  rw [← hz,star_nsmul,smul_dotProduct,← dotProduct_smul,he,star_add,add_dotProduct,
    AddChar.map_add_eq_mul,test,selfDualAddChar_eq_one_of_mem
      (star_dotProduct_mem hx (nsmul_mem hw (4*N))),one_mul]

omit [WeilData E] in
theorem address_integral_dvd (hN : N ≠ 0) (a : 𝓞 E)
    (h : (a : E) • divisionAddress E N ∈ stdLattice E Unit) :
    (N : 𝓞 E) ∣ a := by
  have hm := h ()
  rw [divisionAddress,← mul_smul,Pi.smul_apply,Pi.one_apply,Algebra.smul_def,mul_one] at hm
  refine ⟨⟨_,algebraMap_mem_Ô.mp hm⟩,?_⟩
  apply Subtype.ext
  change (a : E) = ((N : 𝓞 E) : E) * ((a : E) * (N : E)⁻¹)
  rw [show ((N : 𝓞 E) : E) = (N : E) by simp,mul_left_comm,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN),mul_one]

variable {D : Type} [AddCommGroup D] [Module (𝓞 E) D]

theorem exact_order_of_pairing (hN : N ≠ 0) (P : D) (hp : N • P = 0)
    (test : ∀ a : 𝓞 E, a • P = 0 → ∀ b : 𝓞 E, selfDualAddChar E
      (star ((b : E) • divisionAddress E N) ⬝ᵥ (N • ((a : E) • divisionAddress E N))) = 1)
    (a : 𝓞 E) : a • P = 0 ↔ (a : E) • divisionAddress E N ∈ stdLattice E Unit := by
  constructor
  · intro ha
    apply address_integral_of_pairing hN _ (test a ha)
    rw [smul_comm N (a : E),address_clear hN]
    intro i
    rw [Pi.smul_apply,Pi.one_apply,Algebra.smul_def,mul_one]
    exact algebraMap_mem_Ô.mpr a.prop
  · intro ha
    obtain ⟨b,hb⟩ := address_integral_dvd hN a ha
    rw [hb,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul,hp,smul_zero]

end Colmez.Vacuum.WeilComparison
