import ColmezArithmetic.TateAxisPhase
import ColmezArithmetic.StageTangent

/-!
# The diagonal phase of the rational coordinate change

The phase is determined by the image of the rational scalar. It is
therefore independent of the lift of the coefficient field embedding.
The phase convention is that of the inverse action in Axiom Math's
`Lib/Weil/Construction/CrossWeilData.lean`, lines 253–272.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.Vacuum
variable {E : Type} [Field E] [CMType E]

theorem infinityScale_real (W : WeilData E) (w : InfinitePlace E) :
    (‖infinityScale W w‖ : ℂ) = infinityScale W w := by
  unfold infinityScale
  simp only [WeilData.val_scaleIdele_fst,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Complex.ofReal_inv]

theorem phase_formula (V W : WeilData E) {q : E} (hq : q ≠ 0)
    (h : V.j * (q * star q) = W.j) (w : InfinitePlace E) :
    axisPhase V W q w = (‖Φ w q‖ : ℂ) / Φ w q := by
  have hn := norm_axisPhase V W hq h w
  have hq' := (map_ne_zero (Φ w)).mpr hq
  have hw := infinityScale_ne W w
  rw [axisPhase,norm_div,div_eq_iff (norm_ne_zero_iff.mpr (mul_ne_zero hq' hw)),
    one_mul,norm_mul] at hn
  have he := congrArg (fun x : ℝ => (x : ℂ)) hn
  rw [Complex.ofReal_mul,infinityScale_real,infinityScale_real] at he
  rw [axisPhase,he]
  field_simp

end Colmez.Vacuum

namespace Colmez.CMModel.Fock
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {T : EmbeddingType E} {B : CMModel η T}

def rotated (g : B.Fock) (q : (B.L →+* ℂ) → E) (hq : ∀ σ, q σ ≠ 0) : B.Fock where
  unit := g.unit
  z σ i := g.z σ i / ((‖σ (B.φ (B.τ i (q σ)))‖ : ℂ) / σ (B.φ (B.τ i (q σ))))
  pairing σ i := by
    have hz : σ (B.φ (B.τ i (q σ))) ≠ 0 :=
      (map_ne_zero _).mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr (hq σ)))
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz),div_one,g.pairing]

theorem rotated_origin (g : B.Fock) (q : (B.L →+* ℂ) → E) (hq : ∀ σ, q σ ≠ 0)
    {σ : B.L →+* ℂ} (h : q σ = 1) : (g.rotated q hq).z σ = g.z σ := by
  funext i
  simp [rotated,h]

end Colmez.CMModel.Fock
