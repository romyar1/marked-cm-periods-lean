import ColmezArithmetic.SeparationExitTower

/-!
# Evaluation of the exit fraction at good and fixed primes

Outside Q the residue fibre is the single arithmetic-Frobenius label.
At every prime the geometric series with coefficients d/e computes the
complement of the series of exit fractions. Positive exponents are
indexed by n + 1 throughout.
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K M : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    [Field M] [NumberField M] [IsGalois ℚ M]
local notation "X" => (E →ₐ[ℚ] K)

/-- The local radius in the fixed-prime calculation. Its numerator is
the count of chosen embeddings, and e is the absolute ramification index. -/
def residueRadius (S : Set X) (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) : ℝ :=
  ∑' n : ℕ, (residueMarked S τ p ι (n + 1) : ℝ) /
    (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ * (p.val : ℝ)⁻¹ ^ (n + 1)

theorem residueRadius_hasSum (S : Set X) (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) :
    HasSum (fun n : ℕ => (residueMarked S τ p ι (n + 1) : ℝ) /
      (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ * (p.val : ℝ)⁻¹ ^ (n + 1))
        (residueRadius S τ p ι) := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hg := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (by positivity) (inv_lt_one_of_one_lt₀ hp))
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  refine mul_le_of_le_one_left (by positivity) ?_
  have he := (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx_pos ℤ
  apply (div_le_one (Nat.cast_pos.mpr he)).mpr
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (residueFiber_card τ p ι (n + 1)))

theorem residueExit_hasSum (S : Set X) (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) :
    HasSum (fun n : ℕ => residueExit S τ p ι (n + 1) * (p.val : ℝ)⁻¹ ^ (n + 1))
      (1 / (p.val - 1 : ℝ) - residueRadius S τ p ι) := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hg : HasSum (fun n : ℕ => (p.val : ℝ)⁻¹ ^ (n + 1)) (1 / (p.val - 1 : ℝ)) := by
    rw [hasSum_nat_add_iff]
    have he : 1 / (p.val - 1 : ℝ) + ∑ i ∈ range 1, (p.val : ℝ)⁻¹ ^ i =
        (1 - (p.val : ℝ)⁻¹)⁻¹ := by
      simp only [sum_range_one, pow_zero]
      have hp0 : (p.val : ℝ) ≠ 0 := by linarith
      have hp1 : (p.val : ℝ) - 1 ≠ 0 := by linarith
      have hp2 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)).ne'
      field_simp
      ring
    rw [he]
    exact hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
  refine (hg.sub (residueRadius_hasSum S τ p ι)).congr_fun fun n => ?_
  rw [residueExit_eq_one_sub, sub_mul, one_mul]

theorem residueFiber_singleton (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) (h : ℕ)
    (he : (placeOfEmb (ι.comp τ.toRingHom)).asIdeal.ramificationIdx ℤ = 1) :
    residueFiber τ p ι h = {(padicPrimeLift p ι).frob ^ h • τ} := by
  have hc := (residueFiber_card τ p ι h).trans he
  have hm : (padicPrimeLift p ι).frob ^ h • τ ∈ residueFiber τ p ι h := by
    rw [(padicPrimeLift p ι).mem_residueFiber_iff τ _ ι 1 (one_smul _ _) h]
    exact ⟨1, by simp⟩
  obtain ⟨ρ, hρ⟩ := card_eq_one.mp hc
  rw [hρ] at hm
  rw [mem_singleton.mp hm, hρ]

namespace ChosenBottom.Stage
open Scales
variable {S : EmbeddingType E} {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η}
    {x : ℕ} (s : a.Stage x)

/-- The different is prime to every good prime, regardless of the stage. -/
theorem good_unramified (p : Nat.Primes) (ι : s.L →+* PadicAlgCl p.val) (hp : ¬ p.val ∣ a.Q) :
    (placeOfEmb ι).asIdeal.ramificationIdx ℤ = 1 := by
  let := a.t
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  refine Ideal.ramificationIdx_eq_one_iff.mpr (not_dvd_differentIdeal_iff.mp ?_)
  intro hd
  let m := (discr a.F).natAbs * q a.Q x
  have hm : (m : 𝓞 s.L) ∈ (placeOfEmb ι).asIdeal :=
    Ideal.dvd_iff_le.mp hd (stage_different a.F s.L (n := q a.Q x))
  have hm' : (m : ℤ) ∈ (placeOfEmb ι).asIdeal.under ℤ := by simpa [Ideal.mem_under] using hm
  rw [← (padic_place_liesOver ι).over, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hm'
  rcases p.property.dvd_mul.mp hm' with h | h
  · exact hp (((a.data.support p.val p.property).mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)).trans a.refined.base_dvd)
  · exact hp ((a.refined.stage_support p.property).mp h)

/-- A single arithmetic Frobenius test suffices at every good prime. -/
theorem good_exit (α : M →ₐ[ℚ] ℂ) (ρ : s.L →ₐ[ℚ] M)
    (p : Nat.Primes) (ι : M →+* PadicAlgCl p.val) (h : ℕ) (hp : ¬ p.val ∣ a.Q) :
    residueExit (splitType α (s.field.induce S)) ρ p ι h =
      if (padicPrimeLift p ι).frob ^ h • ρ ∈ splitType α (s.field.induce S) then 0 else 1 := by
  let T : Set (s.L →ₐ[ℚ] M) := splitType α (s.field.induce S)
  change residueExit T ρ p ι h = if (padicPrimeLift p ι).frob ^ h • ρ ∈ T then 0 else 1
  rw [residueExit, residueFiber_singleton ρ p ι h (s.good_unramified p (ι.comp ρ.toRingHom) hp)]
  by_cases hm : (padicPrimeLift p ι).frob ^ h • ρ ∈ T <;> simp [Finset.filter_singleton, hm]

variable {α : M →ₐ[ℚ] ℂ} {φ : K →ₐ[ℚ] M} {τ : E →ₐ[ℚ] K}
    {b : ChosenBottom S ((α.comp φ).comp τ)} (t : b.Stage x)

/-- The fixed-prime identity of §9, with the original-field exit
fractions and the actual ramified lift counts on the stage field. -/
theorem long_mark_radius (u : MarkPlaces b.F t.w (t.ζ ^ A x)) (ρ : t.L →ₐ[ℚ] M)
    (hu : α.comp ρ = (Φ u.val).toRatAlgHom) (p : Nat.Primes) (ι : M →+* PadicAlgCl p.val) :
    1 / (p.val - 1 : ℝ) - residueRadius (splitType α (t.field.induce S)) ρ p ι =
      ∑' n : ℕ, localFraction φ (splitType (α.comp φ) S) τ p ι (n + 1) *
        (p.val : ℝ)⁻¹ ^ (n + 1) := by
  have hh := residueExit_hasSum (splitType α (t.field.induce S)) ρ p ι
  simp_rw [t.long_mark_exit u ρ hu p ι] at hh
  exact hh.tsum_eq.symm

end ChosenBottom.Stage
end Colmez
