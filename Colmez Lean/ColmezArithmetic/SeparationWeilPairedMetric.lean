import ColmezArithmetic.SeparationWeilPairedModel
import ColmezArithmetic.StageTangent

/-!
# The tangent scale on a model with the identity comparison

At an embedding where the two exponentials coincide, their diagonal
periods coincide entry by entry. We take this common value as the
tangent. Elsewhere the norm is the geometric mean of the two norms.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {n : ℕ} {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A]

omit [NumberField L] in
set_option maxHeartbeats 850000 in
theorem period_diagonal_unique {σ : L →+* ℂ} {X : A.left.Opens} {z : Fin n → Γ(A.left,X)}
    {u v : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {Λ Γ' : Submodule ℤ (Fin n → ℂ)} {t t' : Fin n → ℂ} {a b : ℝ}
    (hu : IsPeriodDatumOn A z σ u Λ (Matrix.diagonal t) a)
    (hv : IsPeriodDatumOn A z σ v Γ' (Matrix.diagonal t') b)
    (ht : ∀ i, t i ≠ 0) (he : u = v) : t = t' := by
  subst v
  obtain ⟨_,_,_,_,_,_,h,_,_⟩ := hu
  obtain ⟨_,_,_,_,_,_,h',_,_⟩ := hv
  have hmul : (Matrix.diagonal t).mulVec (fun k => t' k / t k) =
      (Matrix.diagonal t').mulVec (fun _ => 1) := by
    funext k
    rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,mul_div_cancel₀ _ (ht k),mul_one]
  funext k
  have heq := h (fun j => t' j / t j) k
  rw [hmul,h'] at heq
  exact (div_eq_one_iff_eq (ht k)).mp heq.symm |>.symm

namespace PairedModel.Data
variable {ψ : K →ₐ[ℚ] L} [ModuleObj (𝓞 E) A] (D : Data η Φ ψ A)

set_option maxHeartbeats 1100000 in
theorem periods_agree {σ : L →+* ℂ} (h : (D.first σ).u = (D.second σ).u) :
    D.model.C.t σ = D.model.D.t σ := by
  have hi := label_comp_injective (typeLabel_injective η Φ) ψ
  exact period_diagonal_unique ((D.chart.metrics hi D.first).datum σ)
    ((D.chart.metrics hi D.second).datum σ) ((D.chart.metrics hi D.first).regular σ) h

def fock : D.model.Fock where
  z := fun σ i => if D.model.C.t σ i = D.model.D.t σ i then D.model.C.t σ i
    else (Real.sqrt (‖D.model.C.t σ i‖ * ‖D.model.D.t σ i‖) : ℂ)
  unit := fun _ => 1
  pairing := by
    intro σ i
    have h : (((1 : (𝓞 D.model.L)ˣ) : 𝓞 D.model.L) : D.model.L) = 1 := rfl
    rw [h,map_one,norm_one,mul_one]
    split
    · next e => rw [e,pow_two]
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]

theorem fock_initial {σ : L →+* ℂ} (h : (D.first σ).u = (D.second σ).u) :
    D.fock.z σ = D.model.C.t σ := by
  funext i
  exact ite_eq_left (congrFun (D.periods_agree h) i)

end PairedModel.Data
end Colmez
