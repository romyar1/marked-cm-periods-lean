import ColmezArithmetic.SeparationIntegralGenerator
import ColmezArithmetic.SeparationIntegralSquare
import ColmezArithmetic.SeparationIntegralFrame

/-!
# The geometric data of a principalized line

The two identities for the polarization need only be supplied at the
distinguished embedding. The normalized integral generator is its own
basis, so its coefficient has exactly the Haar norm of the basis.
-/
noncomputable section
open New New.Arakelov New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat Real
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    (H : IntegralSection B.A) (σ : L →+* ℂ)

def complexMap := σ.comp (algebraMap (𝓞 L) L)

theorem complexMap_injective : Function.Injective (complexMap σ) :=
  σ.injective.comp (IsFractionRing.injective (𝓞 L) L)

def Polarized (E : Type) [Field E] [CMType E] [ModuleObj (𝓞 E) B.A] : Prop :=
  let C := Change.fibreClass (complexMap σ) H.bundle.picClass
  C.ParallelogramLaw ∧
    ∀ (a : 𝓞 E) ⦃T : Over (Spec (of ℂ))⦄ (x y : T ⟶ Change.fibre (A := B.A) (complexMap σ)),
      C.pairing (a • x) y = C.pairing x (star a • y)

omit [WeilData E] in
theorem polarized_integral [ModuleObj (𝓞 E) B.A] (h : H.Polarized σ E) :
    H.bundle.picClass.ParallelogramLaw ∧ H.Adjoint E :=
  ⟨Change.symmetric_of_fibre (complexMap σ) (complexMap_injective σ) h.1,
    fun a _ x y => Change.adjoint_of_fibre (complexMap σ) (complexMap_injective σ)
      a (star a) (h.2 a) x y⟩

def liftEmbedding (τ : L →+* ℂ) : ℂ ≃+* ℂ :=
  (New.exists_ringEquiv_extend rfl σ τ σ.injective τ.injective).choose

theorem lift_comp (τ : L →+* ℂ) : ((liftEmbedding σ τ) : ℂ →+* ℂ).comp σ = τ :=
  RingHom.ext (New.exists_ringEquiv_extend rfl σ τ σ.injective τ.injective).choose_spec

variable {H σ} [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L}
    {Λ : Submodule ℤ (Fin n → ℂ)} {U : CMExponential B.A d σ Λ}
    {I : Type} {e : InfinitePlace E ≃ I} {i : I ≃ Fin n}
    {s : I → ℂ} {hs : ∀ j, s j ≠ 0} {k : H.I} (R : H.SignedFrame B U e i hs k)

theorem SignedFrame.frameLog_of_basis (hb : H.S = H.basis ()) :
    R.chart.frameLog = log ‖R.coefficient‖ := by
  rw [Chart.frameLog,← hb,R.evaluates,log_torus_norm]

end Colmez.Vacuum.IntegralSection
