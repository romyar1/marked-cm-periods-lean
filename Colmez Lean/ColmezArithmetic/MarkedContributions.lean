import ColmezArithmetic.PeriodEntry
import ColmezArithmetic.CanonicalStability

/-!
# The decomposition of a geometric height before any period comparison

Each summand contains its Chern degree, the archimedean metric change,
and the local lattice correction. Summing computes the height of the
scheme directly. No period functional or averaged identity is used.
-/
noncomputable section
open NumberField SharedLean.CM Module Finset
open scoped Classical Real
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

def contribution (i : Fin A.n) : ℂ :=
  (A.C.part A.D i : ℂ) - (Real.log (2 * π) : ℂ) / 2 - (Real.log (rootDiscr E) : ℂ) / 2 +
    conductor K (marked (splitType η S) (A.τ i)) / 2

set_option maxHeartbeats 900000 in
omit [IsCMField E] in
theorem sum_contribution : (∑ i, A.contribution i) = (A.height : ℂ) := by
  have : NeZero A.n := ⟨fun he => (finrank_pos (R := ℚ) (M := E)).ne'
    (A.size.symm.trans (by simp [he]))⟩
  have hc := A.C.height_sub_sum A.D A.pair A.height_dual
    (HodgeChart.single_mem A.frame) (HodgeChart.single_mem A.frame')
  have hd : A.C.height - ∑ i, A.C.part A.D i =
      -(Real.log A.C.index / finrank ℚ A.L + Real.log A.D.index / finrank ℚ A.L) / 2 := by
    rw [hc]
    ring
  have h₁ := HodgeChart.log_index A.distinct (local_integral_labels _) A.frame
  have h₂ := HodgeChart.log_index A.distinct (local_integral_labels _) A.frame'
  have ht := congrArg Complex.ofReal hd
  simp only [contribution,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sum_div,← map_sum,← total_enum A.distinct A.covers,height]
  rw [A.covers] at h₁ h₂
  push_cast at h₁ h₂ ht ⊢
  linear_combination -ht + h₁ / 4 + h₂ / 4

def componentError (i : Fin A.n) : ℂ :=
  A.contribution i + artinZ K 0 (dual (marked (splitType η S) (A.τ i))) +
    conductor K (marked (splitType η S) (A.τ i)) / 2

theorem sum_componentError (ρ : E →ₐ[ℚ] K) :
    (∑ i, A.componentError i) = (A.height : ℂ) - canonicalArtinHeight S := by
  rw [← artinHeightAt_eq_canonical ρ η]
  simp only [componentError,sum_add_distrib,← sum_div,← map_sum,
    ← total_enum A.distinct A.covers,dual_total,sum_contribution,artinHeightAt]
  ring

end Colmez.CMModel
