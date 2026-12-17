import ColmezArithmetic.DirectSign
import ColmezArithmetic.GraphCompatibleModels
import ColmezArithmetic.RectAbsolute
import ColmezArithmetic.RectRatios
import ColmezArithmetic.CanonicalRatiosTransfer
import ColmezArithmetic.AnalyticExtension
import ColmezArithmetic.SeparationHostCompatible

/-!
# The marked period theorem and the height corollary

The only literature input to the main construction is the quadratic
mean equation of Yuan and Zhang for Galois CM fields. The period
functional is constructed, and its values are identified with the
geometric periods for every compatible model and rational Betti pair.
The implications for a given functional or a single height each need
just one instance of the average.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez

def GaloisMeans : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K], MeanFormula K

theorem colmez_from_means (mean : GaloisMeans) :
    (∃ P : AbsolutePeriod, P 1 = (Real.log (2 * π) : ℂ) ∧
      (∀ ω : Qbar →ₐ[ℚ] ℂ, CompatibleRatios ω P) ∧ AllPeriods P) ∧ AllHeights := by
  obtain ⟨P,h1,hP⟩ := analytic_extension
  refine ⟨⟨P,h1,fun ω => ?_,hP⟩,?_⟩
  · exact CMCompatibleRatios.compatible (ω := ω) (hP.compatible_ratios h1
      (ComponentPositive.components_zero (component_positive ω) compatible_models mean))
  · intro E _ _ _ S
    exact ComponentPositive.height_of_means (component_positive IsAlgClosed.lift) compatible_models mean S

variable {K E L : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
    {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod}

/-- Theorem thm:period for a specified geometric period. -/
theorem period_formula (hm : MeanFormula K) (hp : CompatibleRatios ω P)
    (j : K →ₐ[ℚ] Qbar) (u : (K ≃ₐ[ℚ] K) → ℂ) (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    periodOn P j u = artinZ K 0 (dual u) := by
  have h₁ : periodOn P j 1 = artinZ K 0 1 := (sub_eq_zero.mp (hp.unit compatible_models j)).symm
  have ha : AverageZero (conjugation K) (discrepancy (periodOn P j) (artinZ K 0)) := by
    have e := hp.sum_zero compatible_models j (AlgHom.id ℚ K) hm.sum_height
    simp_rw [split_total] at e
    exact (Fintype.sum_equiv (typeEquiv K (ω.comp j)) _ _ (fun _ => rfl)).symm.trans e
  exact (period_iff_oneSign _ _ _ h₁ ha).mpr
    (hp.signs compatible_models (component_positive ω) j) u hc hb

/-- Corollary cor:height for a type, in the Colmez metric. -/
theorem height_formula (S : EmbeddingType E) (hm : MeanFormula (galoisClosureC E)) :
    (stableFaltingsHeight S : ℂ) = canonicalArtinHeight S :=
  ComponentPositive.height_of_closure (component_positive IsAlgClosed.lift) compatible_models hm S

/-- A scheme version with explicit metric conversion and an arbitrary normal splitting field. -/
theorem scheme_height_formula {S : EmbeddingType E}
    {σ : L →+* ℂ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (ht : HasTangentType A σ S) (hm : MeanFormula K) (ρ : E →ₐ[ℚ] K) (η : K →ₐ[ℚ] ℂ) :
    ((faltingsHeight A - Module.finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
      -artinZ K 0 (total (splitType η S)) - conductor K (total (splitType η S)) / 2 := by
  rw [ht.height_eq]
  change (stableFaltingsHeight S : ℂ) = artinHeightAt η S
  rw [artinHeightAt_eq_canonical ρ]
  exact ComponentPositive.height_of_mean (IsAlgClosed.lift : K →ₐ[ℚ] Qbar)
    (component_positive IsAlgClosed.lift) compatible_models hm ρ S

end Colmez
