import SharedLean.TensorLine
import Lib.CM.Colmez.HodgeDualIsogeny

/-!
# Normalized Arakelov degree from a nonzero integral section

The finite term counts the quotient by the section. On a free line the
coordinate of the section contributes equal finite and infinite terms.
The remaining degree depends only on the metric of a basis vector.
-/
noncomputable section
open NumberField Module New.Arakelov SharedLean
open scoped Classical
namespace Colmez
variable {L M : Type} [Field L] [NumberField L] [AddCommGroup M] [Module (𝓞 L) M]

def integralDegree (metric : (L →+* ℂ) → M → ℝ) (v : M) : ℝ :=
  (Real.log (Nat.card (M ⧸ Submodule.span (𝓞 L) {v}) : ℝ) -
    ∑ σ : L →+* ℂ, Real.log (metric σ v)) / finrank ℚ L

theorem log_section_index (e : M ≃ₗ[𝓞 L] 𝓞 L) (v : M) (hv : v ≠ 0) :
    Real.log (Nat.card (M ⧸ Submodule.span (𝓞 L) {v}) : ℝ) =
      ∑ σ : L →+* ℂ, Real.log ‖σ (e v : L)‖ := by
  have hx : e v ≠ 0 := (map_ne_zero_iff e e.injective).mpr hv
  have hy : (e v : L) ≠ 0 := by exact_mod_cast hx
  rw [TensorLine.index_eq e v, sum_log_norm_embeddings _ hy]
  change Real.log (Nat.card ((𝓞 L) ⧸ Ideal.span {e v}) : ℝ) = _
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int,
    Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem integralDegree_eq (e : M ≃ₗ[𝓞 L] 𝓞 L) (metric : (L →+* ℂ) → M → ℝ)
    (w : (L →+* ℂ) → ℝ) (hw : ∀ σ, w σ ≠ 0)
    (hm : ∀ σ v, metric σ v = ‖σ (e v : L)‖ / w σ)
    (v : M) (hv : v ≠ 0) :
    integralDegree metric v = (∑ σ, Real.log (w σ)) / finrank ℚ L := by
  have hx : e v ≠ 0 := (map_ne_zero_iff e e.injective).mpr hv
  have hy : (e v : L) ≠ 0 := by exact_mod_cast hx
  have hz (σ : L →+* ℂ) : ‖σ (e v : L)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hy)
  rw [integralDegree, log_section_index e v hv]
  simp only [hm, Real.log_div (hz _) (hw _), Finset.sum_sub_distrib, sub_sub_cancel]

end Colmez
