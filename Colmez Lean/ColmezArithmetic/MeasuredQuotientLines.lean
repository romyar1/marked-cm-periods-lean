import ColmezArithmetic.MeasuredQuotient

/-!
# The two marked quotient lines, their finite terms and their degree

The two eigenquotients of invariant differentials are free of rank
one by evaluation at the primitive vectors. For either one the
fractional denominator of a scalar x in the resulting coordinates
is x⁻¹ times the unit ideal. The difference between quotient and
full-lattice valuations is the full axis less the projected axis.
-/
noncomputable section
open Module NumberField SharedLean.CM New.Colmez
open scoped Classical Real nonZeroDivisors
namespace Colmez
namespace Measured

variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [DecidableEq ι] {M : Submodule (𝓞 L) (ι → L)}

theorem quotient_denominator {Q : Type} [AddCommGroup Q] [Module (𝓞 L) Q]
    (W : Q ≃ₗ[𝓞 L] 𝓞 L) (x : Lˣ) (z : L) :
    z ∈ rescaled x (⊤ : Ideal (𝓞 L)) ↔ ∃ q : Q, (W q : L) = z * x := by
  rw [mem_rescaled,FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a,_,ha⟩
    obtain ⟨q,rfl⟩ := W.surjective a
    exact ⟨q,ha⟩
  · rintro ⟨q,hq⟩
    exact ⟨W q,Submodule.mem_top,hq⟩

theorem quotient_valuation (x : Lˣ) :
    valuation (rescaled x (⊤ : Ideal (𝓞 L))) = elementLog x := by
  rw [valuation_rescaled x (show (⊤ : Ideal (𝓞 L)) ≠ 0 from top_ne_bot)]
  simp [idealLog]

theorem valuation_gap [Fintype ι] [IsGalois ℚ K] (τ : ι → E →ₐ[ℚ] K)
    (φ : K →ₐ[ℚ] L) (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) (x : Lˣ) :
    ((valuation (rescaled x (⊤ : Ideal (𝓞 L))) -
      valuation (rescaled x (cotangentIdeal τ φ M hM i)) : ℝ) : ℂ) =
      axisDegree (τ i) - projectionDegree (Set.range τ) (τ i) := by
  have hn := full_ne_zero φ (τ i)
  rw [← tensor_denominators τ φ M hτ hM hfg] at hn
  have he := correction τ φ hτ hM hfg i
  rw [idealLog_map,idealLog_map] at he
  have h := congrArg Neg.neg he
  rw [neg_sub,neg_neg] at h
  rw [quotient_valuation,valuation_rescaled x (left_ne_zero_of_mul hn),
    cotangentIdeal_eq,sub_sub_cancel,← h]
  rw [Complex.ofReal_sub,full_log,projected_log (Set.mem_range_self i)]

end Measured

namespace CMModel
open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

def firstQuotient (i : Fin A.n) : W A.frame i ≃ₗ[𝓞 A.L] 𝓞 A.L :=
  quotientLine A.frame i A.C.fg A.paired_hodge.1

def secondQuotient (i : Fin A.n) : W A.transpose_frame i ≃ₗ[𝓞 A.L] 𝓞 A.L :=
  quotientLine A.transpose_frame i A.D.fg A.paired_hodge.2

theorem quotient_classes (i : Fin A.n) (x y : A.Lˣ) (a b : A.L) :
    (a ∈ rescaled x (⊤ : Ideal (𝓞 A.L)) ∧ b ∈ rescaled y (⊤ : Ideal (𝓞 A.L))) ↔
      (∃ q, (A.firstQuotient i q : A.L) = a * x) ∧
      (∃ q, (A.secondQuotient i q : A.L) = b * y) :=
  and_congr (quotient_denominator (A.firstQuotient i) x a) (quotient_denominator (A.secondQuotient i) y b)

omit [IsGalois ℚ K] in
theorem Betti.quotient_degree (b : A.Betti) (i : Fin A.n) (x y : A.Lˣ) :
    2 * A.C.part A.D i = -b.ratio i x y + Real.log (2 * π) +
      valuation (rescaled x (⊤ : Ideal (𝓞 A.L))) + valuation (rescaled y (⊤ : Ideal (𝓞 A.L))) := by
  rw [b.degree,b.ratio_eq,quotient_valuation,quotient_valuation]
  ring

theorem quotient_gaps (i : Fin A.n) (x y : A.Lˣ) :
    ((valuation (rescaled x (⊤ : Ideal (𝓞 A.L))) -
      valuation (rescaled x (cotangentIdeal A.τ A.φ A.C.lattice A.frame i)) : ℝ) : ℂ) =
      axisDegree (A.τ i) - projectionDegree (splitType η S) (A.τ i) ∧
    ((valuation (rescaled y (⊤ : Ideal (𝓞 A.L))) -
      valuation (rescaled y (cotangentIdeal A.transposeLabels A.φ A.D.lattice A.transpose_frame i)) : ℝ) : ℂ) =
      axisDegree (dualLabel (A.τ i)) - projectionDegree (splitType η S)ᶜ (dualLabel (A.τ i)) := by
  have hc := valuation_gap A.τ A.φ A.distinct A.frame A.C.fg i x
  have hd := valuation_gap A.transposeLabels A.φ (dualLabel_involution.injective.comp A.distinct)
    A.transpose_frame A.D.fg i y
  rw [A.covers] at hc
  rw [A.transpose_range] at hd
  exact ⟨hc,hd⟩

end CMModel
end Colmez
