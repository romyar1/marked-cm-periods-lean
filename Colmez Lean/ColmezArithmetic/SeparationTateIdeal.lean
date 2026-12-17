import ColmezArithmetic.SeparationTateClass
import Lib.ClassField.Places.Ideles

/-!
# The polarized ideal attached to an integral finite idele

Pass from the idelic norm identity to the equality of integral
ideals, allowing any unit of the integral finite adeles as a factor.
The integral criterion and lattice membership argument follow Axiom
Math, revision c578e9b1, `New/Congruences/BrumerStark/HilbertIdealFrame.lean`.
-/
noncomputable section
open New NumberField FractionalIdeal IsDedekindDomain SharedLean.CM
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez.Vacuum.BottomFactor
variable {F : Type} [Field F] [CMType F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

private def divisor : (𝔸f F)ˣ →* FIˣ := (exists_idele_divisor_hom (K := F)).choose

private theorem integral_iff (u : (𝔸f F)ˣ) : u.val ∈ Ô F ↔ (divisor u).val ≤ 1 := by
  let A := (divisor u).val
  have ha : A ≠ 0 := (divisor u).ne_zero
  have hc (v : FinPlace F) := (exists_idele_divisor_hom (K := F)).choose_spec.1 u v
  rw [mem_Ô]
  constructor
  · intro h
    have h0 (v : FinPlace F) : 0 ≤ count F v A := (hc v).mp (h v)
    have he : A = (↑(∏ᶠ v : FinPlace F, v.asIdeal ^ (count F v A).toNat) : FI) := by
      calc
        A = ∏ᶠ v : FinPlace F, (v.asIdeal : FI) ^ ((count F v A).toNat : ℤ) := by
          simp only [Int.toNat_of_nonneg (h0 _), finprod_heightOneSpectrum_factorization' F ha]
        _ = _ := by simp [↓zpow_natCast, ← coeIdeal_pow, ← coeIdeal_finprod]
    change A ≤ 1
    rw [he]
    exact coeIdeal_le_one
  · intro h v
    apply (hc v).mpr
    change 0 ≤ count F v A
    simpa only [count_one] using count_mono F v ha h

private theorem principal (a : Fˣ) :
    divisor (principalIdele a) = toPrincipalIdeal (𝓞 F) F a :=
  (exists_idele_divisor_hom (K := F)).choose_spec.2.2.2 a

private theorem inverse_mem (u : (𝔸f F)ˣ) (a : F) :
    algebraMap F (𝔸f F) a * u⁻¹.val ∈ Ô F ↔ a ∈ (divisor u).val := by
  by_cases ha : a = 0
  · simp [ha,show (0 : F) ∈ (divisor u).val from Submodule.zero_mem _]
  change (principalIdele (Units.mk0 a ha) * u⁻¹).val ∈ Ô F ↔ _
  rw [integral_iff,map_mul,map_inv,principal,Units.val_mul,Units.val_inv_eq_inv_val,
    coe_toPrincipalIdeal,← spanSingleton_le_iff_mem]
  let A := divisor u
  change spanSingleton (𝓞 F)⁰ a * A.val⁻¹ ≤ 1 ↔ spanSingleton (𝓞 F)⁰ a ≤ A.val
  constructor
  · intro h
    simpa only [mul_assoc,inv_mul_cancel₀ A.ne_zero,mul_one,one_mul] using mul_le_mul_left h A.val
  · intro h
    simpa only [mul_inv_cancel₀ A.ne_zero] using mul_le_mul_left h A.val⁻¹

private def conjugate (u : (𝔸f F)ˣ) := Units.map (starRingEnd (𝔸f F)).toMonoidHom u

private theorem star_divisor (u : (𝔸f F)ˣ) (b : Ideal (𝓞 F)) (h : (divisor u).val = (b : FI)) :
    (divisor (conjugate u)).val = (((conjugation F).val • b : Ideal (𝓞 F)) : FI) := by
  ext a
  rw [← inverse_mem,← star_star a]
  rw [← conjugate_integral b (star a),← h,← inverse_mem]
  have he : (conjugate u)⁻¹.val = star (u⁻¹.val) := rfl
  rw [he,← star_algebraMap_finAdele,← star_mul']
  exact ⟨fun h => by simpa only [star_star] using star_mem_Ô h,star_mem_Ô⟩

theorem ideal_of_idelic {u : (𝔸f F)ˣ} (hu : u.val ∈ Ô F)
    {ε : (Ô F)ˣ} {t : 𝓞 F} (ht : t ≠ 0)
    (he : u.val * star u.val = ε.val.val * algebraMap F (𝔸f F) (t : F)) :
    ∃ b : (Ideal (𝓞 F))⁰, b.val * ((conjugation F).val • b.val) = Ideal.span {t} := by
  obtain ⟨b,hb₀⟩ := le_one_iff_exists_coeIdeal.mp ((integral_iff u).mp hu)
  have hb := hb₀.symm
  have hb' : b ≠ 0 := by
    intro h
    exact (divisor u).ne_zero (by rw [hb,h,Ideal.zero_eq_bot,coeIdeal_bot])
  let e := Units.map (Ô F).subtype.toMonoidHom ε
  have hk : divisor e = 1 := by
    rw [← MonoidHom.mem_ker,divisor,(exists_idele_divisor_hom (K := F)).choose_spec.2.1,
      idelesUnitOff_empty]
    exact ⟨ε.val.property,ε⁻¹.val.property⟩
  let a := Units.mk0 (t : F) (by exact_mod_cast ht)
  have hmul : u * conjugate u = e * principalIdele a := Units.ext he
  have hh := congrArg (fun x => (divisor x).val) hmul
  simp only [map_mul,hk,one_mul,principal,Units.val_mul,coe_toPrincipalIdeal] at hh
  rw [star_divisor u b hb,hb] at hh
  refine ⟨⟨b,mem_nonZeroDivisors_of_ne_zero hb'⟩,?_⟩
  apply coeIdeal_injective (K := F)
  change ((b * ((conjugation F).val • b) : Ideal (𝓞 F)) : FI) = (Ideal.span {t} : Ideal (𝓞 F))
  rw [coeIdeal_mul,coeIdeal_span_singleton]
  exact hh

/-- The fractional factorization does not require the idele itself to be integral. -/
theorem fractional_of_idelic {u : (𝔸f F)ˣ} {ε : (Ô F)ˣ} {t : 𝓞 F} (ht : t ≠ 0)
    (he : u.val * star u.val = ε.val.val * algebraMap F (𝔸f F) (t : F)) :
    ∃ I J : FI, ConjugateIdeals I J ∧ I * J = (Ideal.span {t} : Ideal (𝓞 F)) := by
  refine ⟨(divisor u).val,(divisor (conjugate u)).val,?_,?_⟩
  · intro a
    rw [← inverse_mem,← inverse_mem]
    have h : (conjugate u)⁻¹.val = star (u⁻¹.val) := rfl
    rw [h,← star_algebraMap_finAdele,← star_mul']
    exact ⟨star_mem_Ô,fun h => by simpa only [star_star] using star_mem_Ô h⟩
  · let e := Units.map (Ô F).subtype.toMonoidHom ε
    have hk : divisor e = 1 := by
      rw [← MonoidHom.mem_ker,divisor,(exists_idele_divisor_hom (K := F)).choose_spec.2.1,
        idelesUnitOff_empty]
      exact ⟨ε.val.property,ε⁻¹.val.property⟩
    let a := Units.mk0 (t : F) (by exact_mod_cast ht)
    have hmul : u * conjugate u = e * principalIdele a := Units.ext he
    have hh := congrArg (fun x => (divisor x).val) hmul
    simp only [map_mul,hk,one_mul,principal,Units.val_mul,coe_toPrincipalIdeal] at hh
    rw [coeIdeal_span_singleton]
    exact hh

end Colmez.Vacuum.BottomFactor
