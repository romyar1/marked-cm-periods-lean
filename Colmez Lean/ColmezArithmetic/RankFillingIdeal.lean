import ColmezArithmetic.RankFillingResidue
import ColmezArithmetic.RankStageColumns

/-!
# Matching the chosen auxiliary ideal

It suffices that the auxiliary generator vanish at the selected
places and that the two products of rational primes agree. Indeed,
for any element vanishing at those places its product with the
conjugate generator vanishes on both halves of the split level.
-/

noncomputable section
open New New.Space New.Filling NumberField SharedLean.CM
open scoped Classical

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {𝔪 : Modulus E} {u : 𝓞 E}

private theorem star_int (x : 𝓞 E) :
    star (algebraMap (𝓞 E) (Ô E) x) = algebraMap (𝓞 E) (Ô E) (star x) :=
  Subtype.ext (star_algebraMap_finAdele (x : E))

set_option maxHeartbeats 450000 in
theorem ideal_match (hm : 𝔪.ideal = Ideal.span {u}) (hu : u * star u = (S.M : 𝓞 E))
    (hv : ∀ p : Places S, u ∈ (place S p).asIdeal) : IdealMatch S 𝔪 := by
  have hM : (S.M : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr
    (mul_ne_zero (S.levelPrime_prime_and_ne 0).1.ne_zero (S.levelPrime_prime_and_ne 1).1.ne_zero)
  have hne : star u ≠ 0 := right_ne_zero_of_mul (hu.trans_ne hM)
  unfold IdealMatch
  rw [hm]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (mem_prod_finPlace_iff (w := place S) S.chosenPlaces_injective).mpr hv
  intro y hy
  have hy' := (mem_prod_finPlace_iff (w := place S) S.chosenPlaces_injective).mp hy
  have hd : (S.M : 𝓞 E) ∣ y * star u := by
    rw [← dvd_iff_Ô hM]
    change algebraMap (𝓞 E) (Ô E) (S.M : 𝓞 E) ∣ algebraMap (𝓞 E) (Ô E) (y * star u)
    rw [map_natCast]
    apply (S.M_dvd_iff _).mpr
    intro p
    have hu₀ := (algebraMap_ResField_eq_zero (w := place S p)).mpr (hv p)
    have hy₀ := (algebraMap_ResField_eq_zero (w := place S p)).mpr (hy' p)
    change reduceAt (place S p) _ = 0 ∧ reduceAt (place S p) _ = 0
    rw [star_int, star_mul, star_star, reduceAt_algebraMap, reduceAt_algebraMap, map_mul,
      map_mul, hu₀, hy₀, zero_mul, zero_mul]
    exact ⟨rfl,rfl⟩
  rw [← hu] at hd
  exact Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_right hne).mp hd)

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    {𝔰 : Shape} (D₀ : Filling s.L 𝔰)

theorem filling_ideal (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal) :
    IdealMatch D₀ (s.characters hx l hc).𝔪 :=
  ideal_match D₀ (s.characters hx l hc).ideal (by rw [hM]; exact (s.branch hx l hc).aux_norm) hv

end Colmez.ChosenBottom.Stage
