import ColmezArithmetic.CMModel
import SharedLean.CM.TracePeriods

/-!
# Betti generators and the metric on a primitive tensor

The rational trace identity is imposed on all translates of one
generator. The individual norm identities follow by separating
embeddings. We then average over the field of definition of the model.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Module Finset
open scoped Classical Real ComplexConjugate
namespace Colmez

/-- The trace-dual axis has unit coordinate ideal. In splitting
coordinates the trace pairing is the ordinary dot product. -/
theorem trace_dual_axis {O A F ι : Type*} [CommRing O] [CommRing A] [Field F] [Algebra O F]
    [Fintype ι] [DecidableEq ι] (e : ι → A →+* O) (i : ι) (x : F) :
    (∀ v ∈ typeLattice e, (∑ j, (Pi.single i x : ι → F) j * algebraMap O F (v j)) ∈
      (algebraMap O F).range) ↔ x ∈ (algebraMap O F).range := by
  have hs (v : ι → O) : (∑ j, (Pi.single i x : ι → F) j * algebraMap O F (v j)) =
      x * algebraMap O F (v i) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [hs]
  refine ⟨fun h => ?_, fun h v _ => (algebraMap O F).range.mul_mem h ⟨v i, rfl⟩⟩
  simpa using h 1 (one_mem_typeLattice _)

namespace CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)

def labelAt (σ : B.L →+* ℂ) (i : Fin B.n) : E →ₐ[ℚ] ℂ :=
  σ.toRatAlgHom.comp (B.φ.comp (B.τ i))

theorem paired_labels (σ : B.L →+* ℂ) :
    Function.Bijective (pairedEmbeddings (B.labelAt σ)) := by
  have hi : Function.Injective (B.labelAt σ) := by
    intro i j h
    exact B.distinct (AlgHom.ext fun x => B.φ.injective (σ.injective (AlgHom.congr_fun h x)))
  refine paired_bijective hi ?_ (by rw [Fintype.card_fin, B.size])
  intro i j he
  have ee : B.τ i = dualLabel (B.τ j) := by
    refine AlgHom.ext fun x => B.φ.injective (σ.injective ?_)
    exact (AlgHom.congr_fun he x).trans
      (IsCMField.complexEmbedding_complexConj E (B.labelAt σ j).toRingHom x).symm
  exact (dualLabel_mem η Φ _).mpr (B.mark j) (ee ▸ B.mark i)

/-- Periods of the primitive cotangent vectors on the two rational
generators. The alternating form is evaluated in the uniformizing
coordinates of the paired charts. -/
structure Betti where
  w : (B.L →+* ℂ) → Fin B.n → ℂ
  z : (B.L →+* ℂ) → Fin B.n → ℂ
  weil : ∀ (σ : B.L →+* ℂ) (x : E),
    ERH.Colmez.hodgePeriodPairing (Fin B.n) (fun i => B.D.t σ i * z σ i)
      (fun i => B.labelAt σ i x * (B.C.t σ i * w σ i)) = (Algebra.trace ℚ E x : ℝ)

namespace Betti
variable {B} (b : B.Betti)

theorem coefficient (σ : B.L →+* ℂ) (i : Fin B.n) :
    B.D.t σ i * b.z σ i * conj (B.C.t σ i * b.w σ i) = 2 * (π : ℂ) * Complex.I := by
  refine trace_coordinates (B.paired_labels σ)
    (fun j => B.D.t σ j * b.z σ j * conj (B.C.t σ j * b.w σ j)) (fun x => ?_) i
  rw [← b.weil σ x]
  change _ = (∑ j, (B.D.t σ j * b.z σ j * conj (B.labelAt σ j x *
    (B.C.t σ j * b.w σ j))).im) / π
  simp only [map_mul, mul_assoc, mul_left_comm, mul_comm]

theorem product (σ : B.L →+* ℂ) (i : Fin B.n) :
    ‖b.w σ i‖ * ‖b.z σ i‖ * (‖B.C.t σ i‖ * ‖B.D.t σ i‖) = 2 * π := by
  have h := congrArg norm (b.coefficient σ i)
  simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h
  exact (by ring : _ = ‖B.D.t σ i‖ * ‖b.z σ i‖ * (‖B.C.t σ i‖ * ‖b.w σ i‖)).trans h

/-- Absolute period of the opposite de Rham class, in the basis
dual to z for the comparison pairing. -/
def opposite (σ : B.L →+* ℂ) (i : Fin B.n) : ℝ := 2 * π / ‖b.z σ i‖

def arch (i : Fin B.n) : ℝ :=
  (∑ σ, Real.log (2 * π * ‖b.w σ i‖ / b.opposite σ i)) / finrank ℚ B.L

theorem log_period (σ : B.L →+* ℂ) (i : Fin B.n) :
    Real.log (2 * π * ‖b.w σ i‖ / b.opposite σ i) = Real.log (2 * π) -
      (Real.log ‖B.C.t σ i‖ + Real.log ‖B.D.t σ i‖) := by
  have he := b.product σ i
  have hp : 2 * π ≠ 0 := by positivity
  have hw := left_ne_zero_of_mul (he ▸ hp : ‖b.w σ i‖ * ‖b.z σ i‖ *
    (‖B.C.t σ i‖ * ‖B.D.t σ i‖) ≠ 0)
  have hc := norm_ne_zero_iff.mpr (B.C.regular σ i)
  have hd := norm_ne_zero_iff.mpr (B.D.regular σ i)
  have hr : 2 * π * ‖b.w σ i‖ / b.opposite σ i = ‖b.w σ i‖ * ‖b.z σ i‖ := by
    rw [opposite, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ hp]
  rw [hr, ← Real.log_mul hc hd, eq_sub_iff_add_eq, ← Real.log_mul hw (mul_ne_zero hc hd), he]

theorem degree (i : Fin B.n) :
    2 * B.C.part B.D i = -b.arch i + Real.log (2 * π) := by
  have hn : (finrank ℚ B.L : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := B.L)).ne'
  simp only [arch, b.log_period, sum_sub_distrib, sum_const, card_univ, Embeddings.card,
    nsmul_eq_mul, HodgeChart.part, New.Arakelov.hodgeMarkedHeight]
  field_simp
  ring

end Betti
end CMModel
end Colmez
