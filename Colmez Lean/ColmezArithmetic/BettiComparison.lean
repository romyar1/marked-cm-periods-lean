import ColmezArithmetic.MeasuredModels
import SharedLean.CM.SplitPeriods

/-!
# Betti comparison at every complex embedding

In each split de Rham frame the two spaces are in trace-dual
coordinates. The comparison maps are CM-equivariant and preserve
the pairing up to a Tate scalar. The equation for the opposite
class follows from these two properties and its unit pairing
with the chosen differential. It is independent of the frames.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

def labelsAt (σ : A.L →+* ℂ) (ρ : E →ₐ[ℚ] K) := σ.toRatAlgHom.comp (A.φ.comp ρ)

omit [IsCMField E] in
theorem labelsAt_injective (σ : A.L →+* ℂ) : Function.Injective (A.labelsAt σ) :=
  fun _ _ h => AlgHom.ext fun x => A.φ.injective (σ.injective (AlgHom.congr_fun h x))

namespace Betti
variable {A} (b : A.Betti)

/-- The frame entries are the coefficients of the two differentials.
An arbitrary nonzero frame at the generic fibre can be used. -/
structure Comparison where
  m : Fin A.n → A.L
  n : Fin A.n → A.L
  hm : ∀ i, m i ≠ 0
  hn : ∀ i, n i ≠ 0
  maps : ∀ σ, SplitComparison (A.labelsAt σ)
  first : ∀ σ i, generatorPeriod ((maps σ).first (Pi.single (A.τ i) (σ (m i)))) = b.w σ i
  second : ∀ σ i, generatorPeriod ((maps σ).second
    (Pi.single (A.transposeLabels i) (σ (n i)))) = b.z σ i

theorem comparison_exists (m n : Fin A.n → A.L) (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0) :
    ∃ C : b.Comparison, C.m = m ∧ C.n = n := by
  have hd (i j : Fin A.n) : A.τ i ≠ A.transposeLabels j := by
    intro h
    have hx : A.τ i ∈ splitType η S := A.mark i
    rw [h] at hx
    exact (dualLabel_mem η S _).mpr (A.mark j) hx
  have h (σ : A.L →+* ℂ) (i : Fin A.n) : ‖b.w σ i‖ * ‖b.z σ i‖ ≠ 0 :=
    left_ne_zero_of_mul ((b.product σ i).symm ▸ (by positivity : 2 * π ≠ 0))
  have hc (σ : A.L →+* ℂ) := SplitComparison.exists_comparison (A.labelsAt σ)
    A.τ A.transposeLabels A.distinct (dualLabel_involution.injective.comp A.distinct)
    hd (fun i => σ (m i)) (fun i => σ (n i)) (b.w σ) (b.z σ)
    (fun i => (map_ne_zero_iff σ σ.injective).mpr (hm i))
    (fun i => (map_ne_zero_iff σ σ.injective).mpr (hn i))
    (fun i => norm_ne_zero_iff.mp (left_ne_zero_of_mul (h σ i)))
    (fun i => norm_ne_zero_iff.mp (right_ne_zero_of_mul (h σ i)))
  choose C _ hC hD using hc
  exact ⟨⟨m,n,hm,hn,C,hC,hD⟩,rfl,rfl⟩

theorem has_comparison : Nonempty b.Comparison := by
  obtain ⟨C,_,_⟩ := b.comparison_exists 1 1 (fun _ => one_ne_zero) (fun _ => one_ne_zero)
  exact ⟨C⟩

namespace Comparison
variable {b} (C : b.Comparison)

def oppositePeriod (σ : A.L →+* ℂ) (i : Fin A.n) :=
  generatorPeriod ((C.maps σ).first (Pi.single (A.transposeLabels i) (σ (C.n i))⁻¹))

theorem opposite_norm (σ : A.L →+* ℂ) (i : Fin A.n) :
    ‖C.oppositePeriod σ i‖ = b.opposite σ i := by
  have hn : σ (C.n i) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (C.hn i)
  rw [oppositePeriod,(C.maps σ).norm_opposite (A.labelsAt_injective σ) _ hn,C.second]
  rfl

def periodRatio (i : Fin A.n) (x y : A.Lˣ) : ℝ :=
  (∑ σ : A.L →+* ℂ, Real.log ‖(2 * (π : ℂ) * Complex.I) *
    (σ (x : A.L) * generatorPeriod ((C.maps σ).first (Pi.single (A.τ i) (σ (C.m i))))) /
      (C.oppositePeriod σ i / σ (y : A.L))‖) / finrank ℚ A.L

theorem periodRatio_eq (i : Fin A.n) (x y : A.Lˣ) :
    C.periodRatio i x y = b.ratio i x y := by
  simp only [periodRatio,ratio,C.first,norm_div,norm_mul,C.opposite_norm,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,mul_one,Complex.norm_ofNat]

end Comparison
end Betti
end Colmez.CMModel
