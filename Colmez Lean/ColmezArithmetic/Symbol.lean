import ColmezArithmetic.Betti
import ColmezArithmetic.Tangent

/-!
# The single-pair period calculation

In the primitive coordinates the first differential has coordinate
ideal the projected lattice. The full de Rham reference ideal is the
full axis. For the class dual to the second differential one takes
the inverse projected ideal. A change of algebraic differentials
changes the two sides of the product formula by the same amount.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Module Finset
open scoped Classical Real
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L]
local notation "X" => (E →ₐ[ℚ] K)
local notation "G" => (K ≃ₐ[ℚ] K)

def idealLog (I : Ideal (𝓞 K)) := Real.log (I.absNorm : ℝ) / finrank ℚ K
def elementLog (x : Lˣ) := Real.log |(Algebra.norm ℚ (x : L) : ℝ)| / finrank ℚ L
def fullIdeal (τ : X) := eigenIdeal (integralLabel (E := E) (K := K)) τ (univ.erase τ)
def projectedIdeal (S : Set X) (τ : X) := hodgeProjection S τ 1

theorem full_log [IsGalois ℚ K] (τ : X) : (idealLog (fullIdeal τ) : ℂ) = axisDegree τ :=
  (differentSum_ideal (different_le_label _ _ (notMem_erase _ _))).symm

theorem projected_log [IsGalois ℚ K] {S : Set X} {τ : X} (ht : τ ∈ S) :
    (idealLog (projectedIdeal S τ) : ℂ) = projectionDegree S τ :=
  (projection_norm ht).trans (projectionDegree_eq ht).symm

theorem idealLog_map (φ : K →ₐ[ℚ] L) (I : Ideal (𝓞 K)) :
    idealLog (Ideal.map (integralLabel φ) I) = idealLog I := log_norm_extended φ I

variable [IsCMField E]
namespace CMModel
variable {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} {B : CMModel η Φ}
namespace Betti
variable (b : B.Betti)

/-- Logarithm of the absolute ratio for the pair (x w, y⁻¹ z').
The two multipliers may be arbitrary nonzero elements of the field
of definition. -/
def ratio (i : Fin B.n) (x y : B.Lˣ) : ℝ :=
  (∑ σ : B.L →+* ℂ, Real.log (2 * π * (‖σ (x : B.L)‖ * ‖b.w σ i‖) /
    (b.opposite σ i / ‖σ (y : B.L)‖))) / finrank ℚ B.L

theorem ratio_eq (i : Fin B.n) (x y : B.Lˣ) :
    b.ratio i x y = b.arch i + elementLog x + elementLog y := by
  have hx (σ : B.L →+* ℂ) (z : B.Lˣ) : ‖σ (z : B.L)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr z.ne_zero)
  have he (σ : B.L →+* ℂ) : Real.log (2 * π * (‖σ (x : B.L)‖ * ‖b.w σ i‖) /
      (b.opposite σ i / ‖σ (y : B.L)‖)) =
      Real.log (2 * π * ‖b.w σ i‖ / b.opposite σ i) + Real.log ‖σ (x : B.L)‖ +
        Real.log ‖σ (y : B.L)‖ := by
    have ht : 2 * π ≠ 0 := by positivity
    have h := left_ne_zero_of_mul ((b.product σ i).symm ▸ ht :
      ‖b.w σ i‖ * ‖b.z σ i‖ * (‖B.C.t σ i‖ * ‖B.D.t σ i‖) ≠ 0)
    have ho : b.opposite σ i ≠ 0 := div_ne_zero ht (right_ne_zero_of_mul h)
    have hr := div_ne_zero (mul_ne_zero ht (left_ne_zero_of_mul h)) ho
    rw [← Real.log_mul hr (hx σ x), ← Real.log_mul (mul_ne_zero hr (hx σ x)) (hx σ y)]
    congr 1
    rw [div_div_eq_mul_div]
    ring
  simp only [ratio, he, sum_add_distrib, add_div, arch, elementLog,
    New.Arakelov.sum_log_norm_embeddings _ x.ne_zero, New.Arakelov.sum_log_norm_embeddings _ y.ne_zero]

/-- Colmez II.2.9.1 in a pair of primitive charts after extension of
the three integral reference ideals to the field of definition. -/
def Symbol (P : Functional G) (i : Fin B.n) (x y : B.Lˣ) : Prop :=
  let W := projectedIdeal (splitType η Φ) (B.τ i)
  let A := fullIdeal (B.τ i)
  let Z := projectedIdeal (splitType η Φ)ᶜ (dualLabel (B.τ i))
  let e := integralLabel B.φ
  2 * P (marked (splitType η Φ) (B.τ i)) =
    (b.ratio i x y : ℂ) -
      ((elementLog x + idealLog (W.map e) - idealLog (A.map e) : ℝ) -
        (-elementLog y - idealLog (Z.map e) : ℝ) : ℂ)

theorem symbol_iff (P : Functional G) (i : Fin B.n) (x y : B.Lˣ) :
    b.Symbol P i x y ↔
      2 * P (marked (splitType η Φ) (B.τ i)) = (b.arch i : ℂ) -
        ((idealLog (projectedIdeal (splitType η Φ) (B.τ i)) : ℂ) - idealLog (fullIdeal (B.τ i)) +
          idealLog (projectedIdeal (splitType η Φ)ᶜ (dualLabel (B.τ i)))) := by
  simp only [Symbol, idealLog_map, ratio_eq, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
  ring_nf

variable [IsGalois ℚ K]

/-- Both comparison identities and the degree from just one symbol. -/
def split {P : Functional G} {i : Fin B.n} {x y : B.Lˣ} (h : b.Symbol P i x y) :
    SplitPeriods η Φ (B.τ i) P (B.C.part B.D i) := by
  let S := splitType η Φ
  let τ := B.τ i
  have ht : τ ∈ S := B.mark i
  have hd : dualLabel τ ∈ Sᶜ := (dualLabel_mem η Φ _).mpr ht
  have hh := (b.symbol_iff P i x y).mp h
  refine ⟨b.arch i, idealLog (projectedIdeal S τ) - idealLog (fullIdeal τ),
    idealLog (projectedIdeal Sᶜ (dualLabel τ)) - idealLog (fullIdeal (dualLabel τ)), ?_, ?_, ?_⟩
  · rw [hh, Complex.ofReal_sub, Complex.ofReal_sub, full_log (dualLabel τ)]
    ring
  · rw [marked_dualLabel, hh, Complex.ofReal_sub, Complex.ofReal_sub, full_log τ,
      full_log (dualLabel τ), axisDegree_eq, axisDegree_eq]
    ring
  · have he := congrArg (fun r : ℝ => (r : ℂ)) (b.degree i)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_neg] at he
    rw [he, Complex.ofReal_sub, Complex.ofReal_sub, projected_log ht, projected_log hd,
      full_log, full_log]
    ring

end Betti

variable (B) (P : Functional (K ≃ₐ[ℚ] K))
def HasSymbol (i : Fin B.n) : Prop := ∃ (b : B.Betti) (x y : B.Lˣ), b.Symbol P i x y

def Symbols : Prop := ∀ i, B.HasSymbol P i

theorem periods [IsGalois ℚ K] (h : B.Symbols P) : B.Periods P := by
  intro i
  obtain ⟨b, x, y, hb⟩ := h i
  exact ⟨b.split hb⟩

end CMModel
end Colmez
