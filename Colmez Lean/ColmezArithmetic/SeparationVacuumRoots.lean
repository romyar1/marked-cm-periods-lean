import ColmezArithmetic.SeparationVacuumPullback
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Algebraic descent of a rigidified root

Removing the top coefficient in each truncation gives simultaneous
uniqueness and descent for powers with constant term one. This
allows power sections of an ample line to determine the original
frame.
-/

noncomputable section
open New MvPowerSeries Finset NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {I : Type} {K : Subfield ℂ} {F G A : MvPowerSeries I ℂ} {N : ℕ}

private theorem top_term {d : I →₀ ℕ} (h : ∀ i < d, coeff i F = coeff i G)
    (V : MvPowerSeries I ℂ) : coeff d (V * (F - G)) =
      V.constantCoeff * (coeff d F - coeff d G) := by
  rw [coeff_mul, sum_eq_single ((0 : I →₀ ℕ),d)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_sub]
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    subst d
    have hi : i ≠ 0 := by intro he; subst i; simp at hne
    rw [map_sub, h j (lt_add_of_pos_left _ (pos_iff_ne_zero.mpr hi)), sub_self, mul_zero]
  · simp

private theorem power_top {d : I →₀ ℕ} (h : ∀ i < d, coeff i F = coeff i G)
    (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1) (N : ℕ) :
    coeff d (F ^ N) - coeff d (G ^ N) = (N : ℂ) * (coeff d F - coeff d G) := by
  have he := top_term h (∑ i ∈ range N, F ^ i * G ^ (N - 1 - i))
  rw [geom_sum₂_mul, map_sub] at he
  simpa [hf,hg] using he

theorem root_unique (hN : N ≠ 0) (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1)
    (he : F ^ N = G ^ N) : F = G := by
  ext d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have ht := power_top ih hf hg N
    rw [he, sub_self, eq_comm, mul_eq_zero] at ht
    exact sub_eq_zero.mp (ht.resolve_left (Nat.cast_ne_zero.mpr hN))

theorem root_descent (hN : N ≠ 0) (hf : F.constantCoeff = 1)
    (h : DefinedOver K (F ^ N)) : DefinedOver K F := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases hd : d = 0
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hf]
      exact one_mem _
    let T : MvPowerSeries I ℂ := fun i => if i < d then coeff i F else 0
    have ht : DefinedOver K T := fun i => by
      change (if i < d then coeff i F else 0) ∈ K
      split
      · exact ih i ‹_›
      · exact zero_mem _
    have he (i : I →₀ ℕ) (hi : i < d) : coeff i F = coeff i T := (ite_eq_left hi).symm
    have h0 : T.constantCoeff = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← he _ (pos_iff_ne_zero.mpr hd),
        coeff_zero_eq_constantCoeff_apply, hf]
    have ht0 : coeff d T = 0 := ite_eq_right (lt_irrefl _)
    have hx := power_top he hf h0 N
    rw [ht0, sub_zero] at hx
    have heq : coeff d F = (coeff d (F ^ N) - coeff d (T ^ N)) / N :=
      (eq_div_iff (Nat.cast_ne_zero.mpr hN)).mpr ((mul_comm _ _).trans hx.symm)
    rw [heq]
    exact K.div_mem (K.sub_mem (h d) (ht.pow N d)) (natCast_mem K N)

theorem DefinedOver.inverse (ha : DefinedOver K A) (h0 : A.constantCoeff ≠ 0) :
    DefinedOver K A⁻¹ := by
  obtain ⟨B,rfl⟩ := ha.lift
  have hb : B.constantCoeff ≠ 0 := by
    intro he
    exact h0 (by simp [he])
  have he : (B.map K.subtype)⁻¹ = (B⁻¹).map K.subtype := by
    calc
      _ = (B.map K.subtype)⁻¹ * ((B * B⁻¹).map K.subtype) := by
        rw [MvPowerSeries.mul_inv_cancel _ hb, map_one, mul_one]
      _ = _ := by rw [map_mul, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ h0, one_mul]
  rw [he]
  intro d
  rw [coeff_map]
  exact (coeff d B⁻¹).property

theorem DefinedOver.rescaled {q : I → ℂ} (hf : DefinedOver K F)
    (hq : ∀ i, q i ∈ K) : DefinedOver K (rescale q F) := by
  intro d
  rw [coeff_rescale]
  exact mul_mem (prod_mem fun i _ => pow_mem (hq i) _) (hf d)

theorem DefinedOver.const {c : ℂ} (hc : c ∈ K) : DefinedOver K (C c : MvPowerSeries I ℂ) := by
  intro d
  rw [coeff_C]
  split
  · exact hc
  · exact zero_mem _

theorem rescale_constant (q : I → ℂ) (F : MvPowerSeries I ℂ) :
    (rescale q F).constantCoeff = F.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

theorem FrameLaw.of_descended {E : Type} [Field E] [CMType E] [WeilData E]
    (ρ : ℂ ≃+* ℂ) {F G : Series E} (hf : F.constantCoeff = 1)
    (h : DefinedOver algebraics F) (he : F.map (ρ : ℂ →+* ℂ) = G) :
    FrameLaw ρ F G := by
  subst G
  refine ⟨hf,by simp [hf],fun a m _ _ => ?_⟩
  let q := fun w : InfinitePlace E => Φ w (a : E)
  have hq (w) : q w ∈ algebraics := mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (a : E)).algHom (Φ w).toRatAlgHom)
  have hm : (F ^ m).constantCoeff ≠ 0 := by simp [hf]
  let U := rescale q F * (F ^ m)⁻¹
  have hu : U.constantCoeff = 1 := by simp [U,hf,rescale_constant]
  have eq : rescale q F = U * F ^ m := by
    rw [show U = _ from rfl, mul_assoc,MvPowerSeries.inv_mul_cancel _ hm,mul_one]
  refine ⟨U,hu,(h.rescaled hq).mul ((h.pow m).inverse hm),eq,?_⟩
  have em : rescale (ρ ∘ q) (F.map (ρ : ℂ →+* ℂ)) =
      (rescale q F).map (ρ : ℂ →+* ℂ) := by
    ext d
    simp [coeff_rescale, Finsupp.prod]
  rw [← map_pow, ← map_mul, ← eq]
  exact em

end Colmez.Vacuum
