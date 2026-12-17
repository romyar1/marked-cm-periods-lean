import Colmez.FinalEstimate
import Colmez.Overfield

/-!
# From the determinant estimates to the period and height formulas

This is a conditional reduction. In particular, the functional equation,
the component formula, the averaged height theorem and the existence of
the image estimates for the new weights are *inputs*. The terms of
the Euler series and the weights used in the estimates are computed from
the same marked type and the same inertia and Frobenius data.
-/

noncomputable section
open NumberField SharedLean.CM Filter Topology Asymptotics
open scoped Real ComplexOrder Classical
namespace Colmez
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- The analytic inputs for one marked type over the fixed field. -/
structure PrimeEstimates (D : FrobeniusData G) (S : Set X) (τ : X)
    (Z : ℂ → Functional G) : Prop where
  count : (fun t : ℝ =>
    (∑ p ∈ Nat.primesLE ⌊t⌋₊, 2 * D.beta S τ p 1 * Real.log p) - t)
      =O[atTop] fun t => t / Real.log (2 * t) ^ 2
  regular : ContinuousAt (fun s => Z s (oddPart (marked S τ))) 1
  euler : ∀ s : ℝ, 1 < s →
    LSeries (eulerCoeff (D.coeff (oddPart (marked S τ)))) s =
      -Z s (oddPart (marked S τ))

theorem sign_from_image_sequence {D : FrobeniusData G} {S : Set X} {τ : X}
    {Z : ℂ → Functional G} (h : PrimeEstimates D S τ Z)
    {H d : ℝ} (hd : 0 < d) (seq : ImageSequence H d (D.beta S τ)) :
    threshold (Z 1) (marked S τ) d ≤ 2 * (H : ℂ) := by
  obtain ⟨him, ht⟩ := tendsto_exit_weight_of_prime_estimate
    (β := D.beta S τ) (ψ := D.coeff (oddPart (marked S τ)))
    (Z := fun s => Z s (oddPart (marked S τ)))
    (fun _ _ _ _ => meanExit_mem _ _ _ _) (fun p j _ _ => D.beta_formula S τ p j)
    h.count h.regular h.euler
  have hr := sign_of_limits hd seq ht
  change (Z 1 (oddPart (marked S τ))).im = 0 at him
  rw [threshold, Complex.le_def]
  simpa [him] using hr

variable {K : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]

/-- This deduction allows a separate auxiliary CM field for each fixed
type and imposes no common speed of convergence over the set of types. -/
theorem period_from_estimates (τ : K →ₐ[ℚ] ℂ)
    (P μ : Functional (K ≃ₐ[ℚ] K)) (Z : ℂ → Functional (K ≃ₐ[ℚ] K)) (H : Heights)
    (D : FrobeniusData (K ≃ₐ[ℚ] K))
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0) (hm : μ 1 = 0)
    (hfe : OddFunctionalEquation (conjugation K) (Z 0) (Z 1) μ)
    (hc : InducedComparison τ P μ H)
    (h : (conjugation K).CMType → ℂ)
    (hcol : ∀ S : (conjugation K).CMType,
      h S - genus (K ≃ₐ[ℚ] K) * Real.log (2 * π) / 2 =
        -P (total S.val) - μ (total S.val) / 2)
    (hyz : (∑ S, h S) / (Fintype.card (conjugation K).CMType : ℂ) =
      -Z 0 (quadraticInd (conjugation K)) / 2 - μ (quadraticInd (conjugation K)) / 4)
    (analytic : ∀ Φ : EmbeddingType K, τ ∈ Φ.val →
      PrimeEstimates D (typeEquiv K τ Φ).val (1 : K ≃ₐ[ℚ] K) Z)
    (images : ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∃ F : Overfield τ,
      Nonempty (ImageSequence (F.height H Φ) (rootDiscr F.L)
        (D.beta (typeEquiv K τ Φ).val (1 : K ≃ₐ[ℚ] K)))) :
    PeriodFormula (conjugation K) P (Z 0) := by
  have hz' := hz.trans trivial_log_derivative
  have hav := averageZero_of_height (conjugation K) P (Z 0) μ hm h
    (fun S => by rw [hz']; exact hcol S) hyz
  apply (period_iff_approx τ P (Z 0) (Z 1) μ H (hp.trans hz'.symm) hz hm hfe hc hav).1.mpr
  intro Φ hΦ δ hδ
  obtain ⟨F, ⟨seq⟩⟩ := images Φ hΦ
  exact ⟨F, (sub_le_self _ (Complex.zero_le_real.mpr hδ.le)).trans
    (sign_from_image_sequence (analytic Φ hΦ) (SharedLean.CM.rootDiscr_pos F.L) seq)⟩

end Colmez
