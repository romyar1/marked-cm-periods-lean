import ColmezArithmetic.ProjectionNorm
import ColmezArithmetic.SplitPeriods

/-!
# The index within a CM type

The logarithm of the index of each coordinate line is the difference
between the root discriminant and the marked conductor. The product
of these norms determines the index of the full Lie lattice.
-/
noncomputable section
open Finset NumberField SharedLean.CM New.Colmez Module
open scoped Classical Real
namespace Colmez
variable {E K ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "τ𝓞" => (integralLabel (E := E) (K := K))
variable [Fintype ι] [DecidableEq ι] {τ : ι → (E →ₐ[ℚ] K)}

omit [Fintype ι] [DecidableEq ι] in
theorem family_injective (hτ : Function.Injective τ) :
    Function.Injective (fun i => integralLabel (τ i)) :=
  integralLabel_injective.comp hτ

variable [IsGalois ℚ K]

theorem family_axis (hτ : Function.Injective τ) (i : ι) :
    eigenIdeal τ𝓞 (τ i) (univ.erase (τ i)) =
      eigenProd (fun j => integralLabel (τ j)) i * hodgeProjection (Set.range τ) (τ i) 1 := by
  rw [hodgeProjection, inv_one, one_smul, label_product _ _ (notMem_erase _ _),
    label_product _ _ (by simp), eigenProd]
  rw [← prod_filter_mul_prod_filter_not (univ.erase (τ i)) (fun ρ => ρ ∈ Set.range τ)]
  congr 1
  · symm
    refine prod_bij (fun j _ => τ j) ?_ (fun _ _ _ _ h => hτ h) ?_ (by intro _ _; rfl)
    · intro j hj
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hτ.ne (mem_erase.mp hj).1, mem_univ _⟩, Set.mem_range_self _⟩
    · intro ρ hρ
      obtain ⟨h, j, rfl⟩ := mem_filter.mp hρ
      exact ⟨j, mem_erase.mpr ⟨fun e => (mem_erase.mp h).1 (congrArg τ e), mem_univ _⟩, rfl⟩
  · apply prod_congr _ (fun _ _ => rfl)
    ext ρ
    by_cases he : ρ = τ i
    · subst ρ
      simp
    · simp [he]

/-- Normalized log norm of the eigen-ideal in the restricted family. -/
theorem family_norm (hτ : Function.Injective τ) (i : ι) :
    ((Real.log ((eigenProd (fun j => integralLabel (τ j)) i).absNorm : ℝ) /
       finrank ℚ K : ℝ) : ℂ) =
      Real.log (rootDiscr E) - conductor K (marked (Set.range τ) (τ i)) := by
  have he := axisDegree_eq (τ i)
  rw [axisDegree, differentSum_ideal (different_le_label _ _ (notMem_erase _ _)),
    family_axis hτ, map_mul, Nat.cast_mul] at he
  have hn : (hodgeProjection (Set.range τ) (τ i) 1).absNorm ≠ 0 := by
    apply mt Ideal.absNorm_eq_zero_iff.mp
    have h := different_le_label (τ i) (univ.filter fun ρ => ρ ∉ Set.range τ) (by simp)
    simp only [hodgeProjection, inv_one, one_smul]
    exact fun e => differentIdeal_ne_bot (le_bot_iff.mp (e ▸ h))
  rw [Real.log_mul (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
    (eigenProd_ne_bot (family_injective hτ) i))) (Nat.cast_ne_zero.mpr hn),
    add_div, Complex.ofReal_add, projection_norm (Set.mem_range_self _)] at he
  exact eq_sub_of_add_eq he

omit [IsGalois ℚ K] [DecidableEq ι] in
theorem total_enum {S : Set (E →ₐ[ℚ] K)} (hτ : Function.Injective τ) (he : Set.range τ = S) :
    (total S : G → ℂ) = ∑ i, marked S (τ i) := by
  symm
  unfold total
  refine sum_bij (fun i _ => τ i) ?_ (fun _ _ _ _ h => hτ h) ?_ (by intro _ _; rfl)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, he ▸ Set.mem_range_self _⟩
  · intro ρ hρ
    have hr := (mem_filter.mp hρ).2
    rw [← he] at hr
    obtain ⟨j, rfl⟩ := hr
    exact ⟨j, mem_univ _, rfl⟩

theorem type_index {m : ℕ} (hτ : Function.Injective τ)
    (hm : m ^ 2 = ∏ i, (eigenProd (fun j => integralLabel (τ j)) i).absNorm) :
    (2 : ℂ) * ((Real.log m / finrank ℚ K : ℝ) : ℂ) =
      Fintype.card ι * (Real.log (rootDiscr E) : ℂ) -
        conductor K (total (Set.range τ)) := by
  have he := congrArg (fun n : ℕ => ((Real.log n / finrank ℚ K : ℝ) : ℂ)) hm
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (eigenProd_ne_bot (family_injective hτ) i))),
    sum_div, Complex.ofReal_sum] at he
  simp only [family_norm hτ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at he
  rw [total_enum hτ rfl, map_sum]
  simpa only [Nat.cast_ofNat, mul_div_assoc, Complex.ofReal_mul, Complex.ofReal_ofNat] using he

end Colmez
