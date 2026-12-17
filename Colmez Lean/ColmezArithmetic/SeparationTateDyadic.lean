import ColmezArithmetic.SeparationTateDescent
import ColmezArithmetic.SeparationBottom

/-!
# The cyclotomic norm congruence modulo four

A unit of the profinite integers is odd. If a has trace one and
ε is an odd real unit, the element 1 + (ε - 1)a has norm ε modulo
four. This construction uses the given odd skew generator directly.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum

theorem rational_unit_odd (u : (Ô ℚ)ˣ) : ∃ y : Ô ℚ, u.val - 1 = 2 * y := by
  obtain ⟨b,x,hx⟩ := exists_dvd_algebraMap_sub (by norm_num : (2 : 𝓞 ℚ) ≠ 0) u.val
  rw [map_ofNat] at hx
  let n := Rat.ringOfIntegersEquiv b
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp (Int.even_mul_pred_self n)
  have he : algebraMap (𝓞 ℚ) (Ô ℚ) b = (n : Ô ℚ) := by
    have hb : b = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by simp [n])
    rw [hb,map_intCast]
  rw [he] at hx
  have hm' : (n : Ô ℚ) * (n - 1 : Ô ℚ) = 2 * (m : Ô ℚ) := by
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_ofNat] using!
      congrArg (fun k : ℤ => (k : Ô ℚ)) hm
  refine ⟨u⁻¹.val * (m - x * ((n : Ô ℚ) + u.val - 1)),?_⟩
  apply u.isUnit.mul_right_inj.mp
  rw [mul_left_comm u.val 2, ← mul_assoc u.val, Units.mul_inv,one_mul]
  linear_combination hm' - ((n : Ô ℚ) + u.val - 1) * hx

variable (F : Type) [Field F] [CMType F] (σ : ℂ ≃+* ℂ)

theorem cyclotomic_odd : ∃ y : Ô F, (cyclotomic F σ).val - 1 = 2 * y := by
  obtain ⟨y,hy⟩ := rational_unit_odd (cyclotomic ℚ σ)
  refine ⟨⟨finAdeleIncl ℚ F y.val,(adeleMap_mem_Ô _).mpr y.property⟩,Subtype.ext ?_⟩
  have hh : (cyclotomic ℚ σ).val.val - 1 = 2 * y.val :=
    congrArg (fun z : Ô ℚ => z.val) hy
  change (cyclotomic F σ).val.val - 1 = 2 * finAdeleIncl ℚ F y.val
  rw [← cyclotomic_inclusion ℚ F]
  simpa only [map_sub,map_mul,map_one,map_ofNat] using congrArg (finAdeleIncl ℚ F) hh

variable {F} {K : Type} [Field K] [CMType K]

theorem trace_one (d : BottomData K F) : ∃ a : Ô F, a + star a = 1 := by
  obtain ⟨b,hb⟩ := d.odd
  have ht : -b + star (-b) = 1 := by
    have hc := congrArg star hb
    rw [star_sub,star_one,d.imaginary,star_mul',star_ofNat] at hc
    rw [star_neg]
    apply mul_left_cancel₀ (by norm_num : (2 : 𝓞 F) ≠ 0)
    linear_combination hb + hc
  refine ⟨algebraMap (𝓞 F) (Ô F) (-b),Subtype.ext ?_⟩
  change algebraMap F (𝔸f F) ((-b : 𝓞 F) : F) + star (algebraMap F (𝔸f F) ((-b : 𝓞 F) : F)) = 1
  rw [star_algebraMap_finAdele,← map_add]
  have he : ((-b : 𝓞 F) : F) + star ((-b : 𝓞 F) : F) = 1 :=
    congrArg (fun a : 𝓞 F => (a : F)) ht
  rw [he,map_one]

theorem norm_mod_four (d : BottomData K F) :
    ∃ w y : Ô F, w * star w = (cyclotomic F σ).val + 4 * y := by
  obtain ⟨a,ha⟩ := trace_one d
  obtain ⟨b,hb⟩ := cyclotomic_odd F σ
  let ε := (cyclotomic F σ).val
  have hs : star ε = ε := Subtype.ext (cyclotomic_star F σ)
  refine ⟨1 + (ε - 1) * a,b ^ 2 * a * star a,?_⟩
  rw [star_add,star_mul',star_sub,star_one,hs]
  change _ = ε + 4 * _
  change ε - 1 = 2 * b at hb
  linear_combination (ε - 1) * ha + (ε - 1 + 2 * b) * a * star a * hb

end Colmez.Vacuum
