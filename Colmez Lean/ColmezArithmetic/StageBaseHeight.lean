import ColmezArithmetic.StageBaseModel
import Lib.CM.Colmez.DegreeBaseChange

/-!
# The normalized degree is independent of the field of definition

Archimedean means do not change since each old embedding has the same
number of extensions. The finite terms of both primitive lattices are
unchanged after normalization by the absolute degree.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM Module Real
open scoped Classical
namespace Colmez
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field T] [NumberField T]

theorem Arch.mean_extend (κ : K →ₐ[ℚ] T) (f : (K →+* ℂ) → ℝ) :
    mean (fun σ : T →+* ℂ => f (σ.comp κ.toRingHom)) = mean f := by
  let := κ.toAlgebra
  have h := sum_comp_algebraMap (K := K) (K' := T) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  have ht : (finrank K T : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := K) (M := T)).ne'
  unfold mean
  change (∑ σ : T →+* ℂ, f (σ.comp (algebraMap K T))) / _ = _
  rw [sum_comp_algebraMap,h,mul_div_mul_left _ _ ht]

namespace CMModel
variable {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E}
    (B : CMModel η Φ) (κ : B.L →ₐ[ℚ] T)

theorem extend_part (g : B.Fock) (i : Fin B.n) :
    (B.extend κ).C.part (B.extend κ).D i = B.C.part B.D i := by
  have h := Arch.mean_extend κ (fun σ => log 1 + log (‖g.z σ i‖ ^ 2))
  have hg := (B.extendFock κ g).mean i 1
  have hf := g.mean i 1
  have eq := hg.symm.trans (h.trans hf)
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (add_left_cancel eq)

variable [IsGalois ℚ K]

set_option maxHeartbeats 950000 in
theorem extend_height (g : B.Fock) : (B.extend κ).C.height = B.C.height := by
  let A := B.extend κ
  have : NeZero B.n := ⟨fun he => (finrank_pos (R := ℚ) (M := E)).ne'
    (B.size.symm.trans (by simp [he]))⟩
  have : NeZero A.n := inferInstanceAs (NeZero B.n)
  have h₁ := B.C.height_sub_sum B.D B.pair B.height_dual
    (HodgeChart.single_mem B.frame) (HodgeChart.single_mem B.frame')
  have h₂ := A.C.height_sub_sum A.D A.pair A.height_dual
    (HodgeChart.single_mem A.frame) (HodgeChart.single_mem A.frame')
  have eq₁ : log A.C.index / finrank ℚ A.L = log B.C.index / finrank ℚ B.L := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    exact (HodgeChart.log_index A.distinct (local_integral_labels _) A.frame).trans
      (HodgeChart.log_index B.distinct (local_integral_labels _) B.frame).symm
  have eq₂ : log A.D.index / finrank ℚ A.L = log B.D.index / finrank ℚ B.L := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    exact (HodgeChart.log_index A.distinct (local_integral_labels _) A.frame').trans
      (HodgeChart.log_index B.distinct (local_integral_labels _) B.frame').symm
  have eq₃ : ∑ i, A.C.part A.D i = ∑ i, B.C.part B.D i :=
    Finset.sum_congr rfl fun i _ => B.extend_part κ g i
  change A.C.height = B.C.height
  rw [eq₃] at h₂
  rw [div_mul_eq_div_div_swap,neg_div,add_div,eq₁,eq₂] at h₂
  rw [div_mul_eq_div_div_swap,neg_div,add_div] at h₁
  exact sub_left_inj.mp (h₂.trans h₁.symm)

end CMModel
end Colmez
