import SharedLean.Artin.ResidueTrace
import ColmezArithmetic.LineInduction
import ColmezArithmetic.SeparationExit

/-!
# Induction at a possibly ramified prime

Averaging over inertia before regrouping the induction formula picks
out exactly the lifts of a specified residue power in the subgroup.
The formula also applies at wild primes.
-/
noncomputable section
open Finset SharedLean.CM SharedLean.Artin TauCeti NumberField
open scoped Pointwise Classical
namespace Colmez
variable {G R : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]

theorem induced_mean (H : Subgroup G) {χ : H → ℂ} (hχ : IsClass χ)
    {P : Ideal R} {g : G} {q : ℕ} (hg : LiftsPower P q g) :
    inertiaMean (P.inertia G) g (H.indClassFun χ) =
      (Fintype.card (P.inertia G) : ℂ)⁻¹ *
        ((Nat.card H : ℂ)⁻¹ * ∑ x : G, residueTrace (x⁻¹ • P) q H χ) := by
  have hf : χ ∈ ClassFunction ℂ H := ClassFunction.mem_iff.mpr fun y x => hχ x y
  have hu : IsUnit (Nat.card H : ℂ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast (Nat.card_pos (α := H)).ne')
  have hi := ClassFunction.mem_iff.mp (Subgroup.indClassFun_mem_classFunction H hf)
  rw [inertiaMean_rotate _ _ (fun x y => hi y x)]
  simp_rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum H hu hf]
  rw [← mul_sum, sum_comm]
  congr 2
  exact sum_congr rfl fun x _ => hg.trace H χ x

variable {K : Type} [Field K] [NumberField K] {p : ℕ}
local notation "A" => (K ≃ₐ[ℚ] K)

theorem PrimeLift.lifts_power (v : PrimeLift K p) (n : ℕ) :
    LiftsPower v.ideal (p ^ n) (v.frob ^ n) :=
  fun x => Ideal.Quotient.eq.mp (v.pow_frob_mod n x)

theorem induced_coeff [IsGalois ℚ K] (H : Subgroup A) {χ : H → ℂ}
    (hχ : IsClass χ) (hp : p.Prime) (n : ℕ) :
    (arithmeticData K).coeff (H.indClassFun χ) p n =
      (Fintype.card ((arithmeticLift K hp).ideal.inertia A) : ℂ)⁻¹ *
        ((Nat.card H : ℂ)⁻¹ *
          ∑ x : A, residueTrace (x⁻¹ • (arithmeticLift K hp).ideal) (p ^ n) H χ) := by
  simpa only [FrobeniusData.coeff, arithmeticData, hp, ↓reduceDIte] using
    induced_mean H hχ ((arithmeticLift K hp).lifts_power n)

end Colmez
