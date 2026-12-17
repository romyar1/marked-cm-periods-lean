import ColmezArithmetic.Symbol

/-!
# Normalization on the trivial character

Reverse the two differentials in the period ratio. The logarithms of
the finite reference ideals cancel term by term, and the two factors
of 2π remain at every infinite embedding.
-/
noncomputable section
open NumberField SharedLean.CM Finset Module
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)

theorem marked_opposite_add (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) :
    (marked (splitType η Φ) τ : G → ℂ) + marked (splitType η Φ) (dualLabel τ) = 1 := by
  rw [← marked_dualLabel η Φ τ,marked,marked,← map_add,← (av_one : av (1 : G → ℂ) = 1)]
  apply congrArg av
  funext g
  by_cases h : g • dualLabel τ ∈ splitType η Φ <;> simp [markedRaw,ind,h]

namespace CMModel.Betti
variable {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} {B : CMModel η Φ}
    (b : B.Betti) (i : Fin B.n) (x y : B.Lˣ)

def reverseRatio : ℝ :=
  (∑ σ : B.L →+* ℂ, Real.log (2 * π * (b.opposite σ i / ‖σ (y : B.L)‖) /
    (‖σ (x : B.L)‖ * ‖b.w σ i‖))) / finrank ℚ B.L

theorem ratio_add_reverse : b.ratio i x y + b.reverseRatio i x y = 2 * Real.log (2 * π) := by
  have hu (σ : B.L →+* ℂ) (a : B.Lˣ) : ‖σ (a : B.L)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr a.ne_zero)
  have ht : 2 * π ≠ 0 := by positivity
  have hs (σ : B.L →+* ℂ) :
      Real.log (2 * π * (‖σ (x : B.L)‖ * ‖b.w σ i‖) / (b.opposite σ i / ‖σ (y : B.L)‖)) +
      Real.log (2 * π * (b.opposite σ i / ‖σ (y : B.L)‖) / (‖σ (x : B.L)‖ * ‖b.w σ i‖)) =
      2 * Real.log (2 * π) := by
    have hw := left_ne_zero_of_mul ((b.product σ i).symm ▸ ht :
      ‖b.w σ i‖ * ‖b.z σ i‖ * (‖B.C.t σ i‖ * ‖B.D.t σ i‖) ≠ 0)
    have hx := mul_ne_zero (hu σ x) (left_ne_zero_of_mul hw)
    have hy : b.opposite σ i / ‖σ (y : B.L)‖ ≠ 0 :=
      div_ne_zero (div_ne_zero ht (right_ne_zero_of_mul hw)) (hu σ y)
    rw [← Real.log_mul (div_ne_zero (mul_ne_zero ht hx) hy) (div_ne_zero (mul_ne_zero ht hy) hx),
      two_mul (Real.log (2 * π)), ← Real.log_mul ht ht]
    congr 1
    field_simp
    exact div_self (mul_ne_zero (left_ne_zero_of_mul hw) (div_ne_zero ht (right_ne_zero_of_mul hw)))
  rw [ratio,reverseRatio,← add_div,← sum_add_distrib]
  simp_rw [hs]
  rw [sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (finrank_pos (R := ℚ) (M := B.L)).ne')

def OppositeSymbol (P : Functional G) : Prop :=
  let W := projectedIdeal (splitType η Φ) (B.τ i)
  let A := fullIdeal (B.τ i)
  let Z := projectedIdeal (splitType η Φ)ᶜ (dualLabel (B.τ i))
  let e := integralLabel B.φ
  2 * P (marked (splitType η Φ) (dualLabel (B.τ i))) =
    (b.reverseRatio i x y : ℂ) -
      ((-elementLog y - idealLog (Z.map e) : ℝ) -
        (elementLog x + idealLog (W.map e) - idealLog (A.map e) : ℝ) : ℂ)

theorem normalize {P : Functional G} (h : b.Symbol P i x y) (h' : b.OppositeSymbol i x y P) :
    P 1 = (Real.log (2 * π) : ℂ) := by
  have hh := congrArg (fun r : ℝ => (r : ℂ)) (b.ratio_add_reverse i x y)
  dsimp only [Symbol, OppositeSymbol] at h h'
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
  rw [← marked_opposite_add η Φ (B.τ i), map_add]
  linear_combination h / 2 + h' / 2 + hh / 2

end CMModel.Betti
end Colmez
