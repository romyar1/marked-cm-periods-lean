import ColmezArithmetic.Paper
import ColmezArithmetic.CanonicalSignature

/-!
# The precise literature input on abelian schemes

Theorem 1.1 of X. Yuan and S.-W. Zhang, *On the averaged Colmez
conjecture*, Ann. of Math. 187 (2018), 533–638, with their erratum
198 (2023), 867–878. See also Andreatta, Goren, Howard and Madapusi Pera.
Here the input is restricted to Galois CM fields. The finite quadratic
L-series is specified by its ideal coefficients. The discriminant
term is the norm of the relative different times the base discriminant.

This file proves equivalence with the intrinsic mean equation and
the deduction of the paper's conclusions. It does not assume the
averaged theorem as a Lean axiom.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]

def SignatureHeight (S : EmbeddingType E) (h : ℝ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (σ : M →+* ℂ)
    (A : Over (Spec (of (𝓞 M)))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
    HasSignature A σ S ∧ h = faltingsHeight A

theorem signatureHeight_iff (S : EmbeddingType E) (h : ℝ) :
    SignatureHeight S h ↔ h = typeHeight S := by
  rw [← tangentHeight_iff S h]
  constructor
  · rintro ⟨M,hM,hN,σ,A,hA,act,ht,hh⟩
    exact ⟨M,hM,hN,σ,A,hA,act,(signature_iff_tangentType σ S).mp ht,hh⟩
  · rintro ⟨M,hM,hN,σ,A,hA,act,ht,hh⟩
    exact ⟨M,hM,hN,σ,A,hA,act,(signature_iff_tangentType σ S).mpr ht,hh⟩

variable (K : Type) [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
local notation "F" => maximalRealSubfield K

omit [IsGalois ℚ K] in
theorem quadratic_discriminant_product :
    quadraticLogDiscr K = Real.log
      (((differentIdeal (𝓞 F) (𝓞 K)).absNorm : ℝ) * ((discr F).natAbs : ℝ)) := by
  rw [quadraticLogDiscr,natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K),
    Algebra.IsQuadraticExtension.finrank_eq_two F K,Nat.cast_mul,Nat.cast_pow]
  have h := (SharedLean.CM.discr_abs_pos F).ne'
  congr 1
  field_simp

def YuanZhang : Prop :=
  ∀ (H : EmbeddingType K → ℝ), (∀ S, SignatureHeight S (H S)) →
    ∀ f : ℂ → ℂ, QuadraticSeries K f →
      (∑ S, H S) / 2 ^ finrank ℚ F =
        -(1 / 2 : ℝ) * (deriv f 0 / f 0).re -
          (1 / 4 : ℝ) * Real.log
            (((differentIdeal (𝓞 F) (𝓞 K)).absNorm : ℝ) * ((discr F).natAbs : ℝ))

theorem yuanZhang_iff : YuanZhang K ↔ MeanFormula K := by
  rw [MeanFormula,← realAverage_iff K typeHeight]
  constructor
  · intro h f hf
    rw [quadratic_discriminant_product]
    exact h typeHeight (fun S => (signatureHeight_iff S _).mpr rfl) f hf
  · intro h H hh f hf
    rw [← quadratic_discriminant_product,show H = typeHeight from
      funext fun S => (signatureHeight_iff S _).mp (hh S)]
    exact h f hf

theorem colmez_of_yuan_zhang
    (avg : ∀ (M : Type) [Field M] [NumberField M] [IsCMField M] [IsGalois ℚ M], YuanZhang M) :
    PeriodAndHeight :=
  colmez_paper fun M _ _ _ _ => (yuanZhang_iff M).mp (avg M)

theorem HasSignature.colmez {S : EmbeddingType E} {σ : L →+* ℂ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (ht : HasSignature A σ S) (avg : YuanZhang K) (ρ : E →ₐ[ℚ] K) (η : K →ₐ[ℚ] ℂ) :
    ((faltingsHeight A - finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
      -artinZ K 0 (total (splitType η S)) - conductor K (total (splitType η S)) / 2 :=
  scheme_height_formula ((signature_iff_tangentType σ S).mp ht) ((yuanZhang_iff K).mp avg) ρ η

end Colmez
