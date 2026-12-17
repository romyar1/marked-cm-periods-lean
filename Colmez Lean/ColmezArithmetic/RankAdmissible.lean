import ColmezArithmetic.RankMomentRatio
import ColmezArithmetic.RankSiegel
import ColmezArithmetic.RankFillingSurjective

/-!
# Admissibility of the marked filling

The only Bessel input is the specified local type. The chosen
levels, skew element, defect ideal, exact class count, moment
window and Siegel bound supply all twelve admissibility conditions.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem index_estimate (he :
    (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) =
      (S.N ^ 𝔰.k - 1 : ℕ) ^ Fintype.card (InfinitePlace E)) :
    (S.N ^ 𝔰.k / S.b) ^ Core.numInfPlaces E ≤
      (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) := by
  have hk := S.thousand_mul_le_k
  have hn := S.N_prime.two_le.trans (Nat.le_self_pow (by omega : 𝔰.k ≠ 0) S.N)
  have hb := S.thousand_le_b
  have hn' : (2 : ℝ) ≤ (S.N : ℝ)^𝔰.k := by exact_mod_cast hn
  rw [he, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) (hr : a.SkewRoom x)

include hr in
set_option maxHeartbeats 1500000 in
theorem fillingData_admissible [W : WeilData s.L]
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : W.α⁻¹.val ∈ Ô s.L)
    (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hB : s.RealType hx l Y F B) :
    (s.fillingData hx l hc h B).IsAdmissible := by
  let D₀ := s.fillingData hx l hc h B
  have hd := s.fillingData_positive hx l hc h Y F B hB
  have hE : 0 < D₀.identitySecondMoment :=
    mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr hd)
  have hm := s.fillingData_moments hx l hc h Y F B hB
  have hR := s.fillingData_real hx l hc h B hr hj
  exact {
    sourceLevel_eq := s.fillingData_source hx l hc h B
    reduction_surjective := reduction_surjective D₀
    norm_deltaE_le := fun v ↦ (hR v).1
    one_le_abs_realM := fun v ↦ (hR v).2.1
    abs_realM_le := fun v ↦ (hR v).2.2
    N_le := s.fillingData_terminal hx l hc h B
    mul_identitySecondMoment_le := (le_div_iff₀ hE).mp hm.1
    mainSecondMoment_le := (div_le_iff₀ hE).mp hm.2
    card_besselCoord_le := s.fillingData_coord_le hx l hc h Y F B hB
    le_relIndex := index_estimate D₀ (s.fillingData_index hx l hc h B)
    defectDenNorm_le := s.fillingData_denominator hx l hc h B hr hj hi
    scaledSiegelConst_le := scaled_siegel D₀ (s.fillingData_classes hx l hc h B)
      (s.fillingData_error hx l hc h B) }

include hr in
theorem marked_admissible :
    letI : WeilData s.L := s.weil.some.data
    ∀ (Y : s.Lower) (F : s.InitialGrading l Y)
      (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f),
      s.RealType hx l Y F B → (s.fillingData hx l hc h B).IsAdmissible := by
  let : WeilData s.L := s.weil.some.data
  exact s.fillingData_admissible hx l hc h hr s.weil.some.j_eq s.weil.some.integral

end Colmez.ChosenBottom.Stage
