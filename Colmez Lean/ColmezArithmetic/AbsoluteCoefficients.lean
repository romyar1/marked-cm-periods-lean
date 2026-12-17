import ColmezArithmetic.CanonicalStability
import ColmezArithmetic.Main

/-!
# Inflation of Euler coefficients on balanced class functions

The marked coefficient identity at a prime power implies the identity
for every balanced class function by the single-pair change of sign.
The larger normal field need not be a CM field.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.Artin New.Colmez New ArithmeticFunction
open scoped Classical Real
namespace Colmez
variable {K L : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    [Field L] [NumberField L] [IsGalois ℚ L]
local notation "G" => (K ≃ₐ[ℚ] K)

theorem coeff_balanced_inflation (φ : K →ₐ[ℚ] L) (p : Nat.Primes) (m : ℕ)
    {u : G → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    (arithmeticData L).coeff (pullAlong φ u) p.val m =
      (arithmeticData K).coeff u p.val m := by
  let R := ((arithmeticData L).coeffLinear p.val m).comp (pullAlong φ) -
    (arithmeticData K).coeffLinear p.val m
  have h1 : R 1 = 0 := by
    change (arithmeticData L).coeff 1 p.val m - (arithmeticData K).coeff 1 p.val m = 0
    simp [FrobeniusData.coeff,inertiaMean,Fintype.card_ne_zero]
  have hi (T : (conjugation K).CMType) : R (av (ind T.val)) = 0 := by
    have hm : (markedRaw T.val (1 : G) : G → ℂ) = ind T.val := by
      funext g
      change ind T.val (g * 1) = _
      rw [mul_one]
    rw [← hm]
    let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
    obtain ⟨S,rfl⟩ := (typeEquiv K (ι.comp φ)).surjective T
    change R (markedAt (ι.comp φ) S) = 0
    rw [markedAt_split]
    change (arithmeticData L).coeff (pullAlong φ
      (marked (splitType (ι.comp φ) S) (AlgHom.id ℚ K))) p.val m -
      (arithmeticData K).coeff (marked (splitType (ι.comp φ) S) (AlgHom.id ℚ K)) p.val m = 0
    rw [← marked_inflation,marked_coeff_inflation,sub_self]
  have h := balanced_vanish (conjugation K) (R.comp av) (by simp [h1]) hi hb
  rw [LinearMap.comp_apply,av_of_class hc] at h
  exact sub_eq_zero.mp h

theorem eulerCoeff_balanced_inflation (φ : K →ₐ[ℚ] L)
    {u : G → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    eulerCoeff ((arithmeticData L).coeff (pullAlong φ u)) =
      eulerCoeff ((arithmeticData K).coeff u) := by
  funext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p,h,hp,hh,rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [eulerCoeff_prime_pow _ hp hh,eulerCoeff_prime_pow _ hp hh,
      coeff_balanced_inflation φ ⟨p,hp⟩ h hc hb]
  simp [eulerCoeff,vonMangoldt_eq_zero_iff.mpr hn]

end Colmez
