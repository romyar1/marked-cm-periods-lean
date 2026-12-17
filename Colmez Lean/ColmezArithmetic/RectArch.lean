import ColmezArithmetic.RectEntry
import ColmezArithmetic.RetractDual
import Lib.CM.Colmez.HodgeDualIsogeny

/-!
# Archimedean comparison for a quotient and its dual inclusion

The row points from the induced type to the original type. Its tangent
entry occurs in the numerator for the induced height minus the original
height. The dual column entry occurs in the denominator.
-/

noncomputable section
namespace Colmez.Rect
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open ERH.Colmez SharedLean.CM
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1200000

variable {n m : ℕ} {K : Type} [Field K] [NumberField K]
local notation "I" => Fin n
local notation "J" => Fin m

theorem adjoint_entry (F : (I → ℂ) →L[ℂ] (J → ℂ)) (G : (J → ℂ) →L[ℂ] (I → ℂ))
    (hadj : ∀ w z, hodgePeriodPairing I (G w) z = hodgePeriodPairing J w (F z))
    (i : I) (j : J) :
    G (Pi.single j 1) i = conj (F (Pi.single i 1) j) := by
  have eq (w : J → ℂ) : G w = periodAdjoint F.toLinearMap w := by
    apply LinearMap.ker_eq_bot.mp (hodgePeriodPairing_nondegenerate I).ker_eq_bot
    exact LinearMap.ext fun z =>
      (hadj w z).trans (PeriodSummand.hodge_adjoint F.toLinearMap w z).symm
  rw [eq,periodAdjoint,Matrix.toLin'_apply,Matrix.mulVec_single_one]
  rfl

theorem norm_entry (F : (I → ℂ) →L[ℂ] (J → ℂ)) (G : (J → ℂ) →L[ℂ] (I → ℂ))
    (hadj : ∀ w z, hodgePeriodPairing I (G w) z = hodgePeriodPairing J w (F z))
    (i : I) (j : J) {a a' b b' c c' : ℂ}
    (hf : b * c = F (Pi.single i 1) j * a)
    (hg : a' * c' = G (Pi.single j 1) i * b') :
    ‖a‖ * ‖a'‖ * ‖c'‖ = ‖b‖ * ‖b'‖ * ‖c‖ := by
  rw [adjoint_entry F G hadj i j] at hg
  have h₁ := congrArg norm hf
  have h₂ := congrArg norm hg
  simp only [norm_mul,Complex.norm_conj] at h₁ h₂
  rw [mul_assoc,h₂]
  calc
    _ = ‖b'‖ * (‖F (Pi.single i 1) j‖ * ‖a‖) := by ring
    _ = _ := by rw [← h₁]; ring

theorem part_change (a a' : (K →+* ℂ) → I → ℂ) (b b' : (K →+* ℂ) → J → ℂ)
    (i : I) (j : J) (c c' : K) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (ha : ∀ σ, a σ i ≠ 0) (ha' : ∀ σ, a' σ i ≠ 0)
    (hb : ∀ σ, b σ j ≠ 0) (hb' : ∀ σ, b' σ j ≠ 0)
    (h : ∀ σ, ‖a σ i‖ * ‖a' σ i‖ * ‖σ c'‖ = ‖b σ j‖ * ‖b' σ j‖ * ‖σ c‖) :
    2 * (hodgeMarkedHeight K a a' i - hodgeMarkedHeight K b b' j) =
      (Real.log |(Algebra.norm ℚ c : ℝ)| - Real.log |(Algebra.norm ℚ c' : ℝ)|) /
        Module.finrank ℚ K := by
  have eq := hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs (ι := Unit)
    (fun σ _ => b σ j) (fun σ _ => b' σ j) (fun σ _ => a σ i) (fun σ _ => a' σ i)
    (fun _ => c') (fun _ => c) () hb hb' ha ha' hc' hc h
  change hodgeMarkedHeight K a a' i - hodgeMarkedHeight K b b' j = _ at eq
  rw [eq,div_mul_eq_div_div_swap,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

end Colmez.Rect
