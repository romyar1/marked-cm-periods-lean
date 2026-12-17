import ColmezArithmetic.ConjIdeals
import Lib.Shimura.Uniformisation.AdelicFrames

/-!
# Division points of a full CM lattice

Every fractional ideal of the maximal order is locally principal.
Approximating one finite adelic generator at the prescribed denominator
gives a generator for the division group even for a nonprincipal ideal.
-/
noncomputable section
open NumberField New New.Space New.Variety
open scoped Classical nonZeroDivisors
namespace Colmez.Stable
variable {E : Type} [Field E] [NumberField E]

set_option maxHeartbeats 1200000 in
theorem division_generator (J : FractionalIdeal (𝓞 E)⁰ E) (hJ : J ≠ 0)
    {m : ℕ} (hm : m ≠ 0) :
    ∃ b : E, m • b ∈ J ∧ ∀ a : E, m • a ∈ J → ∃ c : 𝓞 E, a - (c : E) * b ∈ J := by
  obtain ⟨t,ht⟩ := Vacuum.exists_finiteGenerator_of_fractionalIdeal J hJ
  let f := algebraMap E (𝔸f E)
  let u := (isUnit_natCast_finAdele (E := E) hm).unit
  let g := Matrix.GeneralLinearGroup.scalar Unit t
  obtain ⟨y,hy⟩ := frameTorsionClass_surjective (g := g) (torsionClass (fun _ => u.inv))
  let b := y ()
  have hb : t.inv * f b - u.inv ∈ Ô E := by
    have hz := (torsionClass_eq_iff.mp hy) ()
    change frameCoords g y () - u.inv ∈ Ô E at hz
    simpa [g,frameCoords,← map_inv,Matrix.GeneralLinearGroup.scalar,Matrix.mulVec,
      dotProduct,LinearMap.compLeft] using! hz
  have mul (x : E) : m • x ∈ J ↔ (m : 𝔸f E) * (t.inv * f x) ∈ Ô E := by
    rw [ht,map_nsmul,nsmul_eq_mul,mul_left_comm]
  refine ⟨b,(mul _).mpr ?_,fun a ha => ?_⟩
  · have h := (Ô E).mul_mem (natCast_mem (Ô E) m) hb
    rw [mul_sub,show (m : 𝔸f E) * u.inv = 1 from u.val_inv] at h
    simpa only [sub_add_cancel] using (Ô E).add_mem h (Ô E).one_mem
  · let w : Ô E := ⟨_,(mul a).mp ha⟩
    obtain ⟨c,d,hd⟩ := exists_dvd_algebraMap_sub (a := (m : 𝓞 E)) (Nat.cast_ne_zero.mpr hm) w
    rw [map_natCast] at hd
    have eq : f c - (m : 𝔸f E) * (t.inv * f a) = (m : 𝔸f E) * d.val := by
      simpa only [Subring.coe_mul,Subring.coe_natCast,coe_algebraMap_Ô] using!
        congrArg (fun z : Ô E => z.val) hd
    have hc : f c ∈ Ô E := algebraMap_mem_Ô.mpr c.prop
    refine ⟨c,(ht _).mpr ?_⟩
    have hv : t.inv * f a = f c * u.inv - d.val := by
      apply (isUnit_natCast_finAdele hm).mul_right_inj.mp
      rw [mul_sub,mul_left_comm (m : 𝔸f E) (f c),show (m : 𝔸f E) * u.inv = 1 from u.val_inv,mul_one]
      linear_combination -eq
    change t.inv * f (a - (c : E) * b) ∈ Ô E
    rw [map_sub,map_mul,mul_sub,hv,mul_left_comm t.inv (f c)]
    rw [show f c * u.inv - d.val - f c * (t.inv * f b) =
      -d.val - f c * (t.inv * f b - u.inv) by ring]
    exact (Ô E).sub_mem ((Ô E).neg_mem d.property) ((Ô E).mul_mem hc hb)

end Colmez.Stable
