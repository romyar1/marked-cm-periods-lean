import ColmezArithmetic.ConjugateKernel
import ColmezArithmetic.IdealMaps
import ColmezArithmetic.DiagonalPeriods
import Lib.CM.Colmez.FractionalIdealIndex

/-!
# Degree of the ideal isogeny from a single pair of complex tori

The source maps to IJ in the target lattice J at one embedding.
The kernel has cardinality the ideal norm at all embeddings. Together
with integral CM multiplications this constructs the isogeny data.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped nonZeroDivisors
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {I : Ideal (𝓞 E)} {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

def idealGroup (J : FractionalIdeal (𝓞 E)⁰ E) : AddSubgroup E :=
  (J : Submodule (𝓞 E) E).toAddSubgroup

theorem ideal_index (I : Ideal (𝓞 E)) {J : FractionalIdeal (𝓞 E)⁰ E} (hj : J ≠ 0) :
    (idealGroup ((I : FractionalIdeal (𝓞 E)⁰ E) * J)).relIndex (idealGroup J) = I.absNorm := by
  have hle : (I : FractionalIdeal (𝓞 E)⁰ E) * J ≤ J :=
    calc
      _ ≤ 1 * J := by gcongr; exact FractionalIdeal.coeIdeal_le_one
      _ = J := one_mul _
  have h := relIndex_eq_absNorm _ J hj hle
  rw [mul_assoc,mul_inv_cancel₀ hj,mul_one,FractionalIdeal.coeIdeal_absNorm] at h
  exact Nat.cast_injective (R := ℚ) h

variable {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ}
    {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')

def IdealLift (I : Ideal (𝓞 E)) (f : A ⟶ B) : Prop :=
  ∃ (F : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (J : FractionalIdeal (𝓞 E)⁰ E)
    (t : E →+ (Fin n → ℂ)), J ≠ 0 ∧ Function.Injective t ∧
    (∀ v, V.u (F v) = U.u v ≫ f) ∧
    (∀ w, w ∈ (idealGroup ((I : FractionalIdeal (𝓞 E)⁰ E) * J)).map t ↔ F.symm w ∈ Λ) ∧
    Λ'.toAddSubgroup = (idealGroup J).map t

set_option maxHeartbeats 800000 in
theorem kernel_degree {f : A ⟶ B} [IsAdditive f] (h : IdealLift U V I f) (τ : L →+* ℂ) :
    Nat.card (compHom f (T := Over.mk (complexBase τ))).ker = I.absNorm := by
  obtain ⟨F,J,t,hj,ht,hf,hs,hd⟩ := h
  let M := ((idealGroup ((I : FractionalIdeal (𝓞 E)⁰ E) * J)).map t).toIntSubmodule
  have hm : ∀ w, w ∈ M ↔ F.symm w ∈ Λ := hs
  rw [kernel_card_conjugate f τ σ,card_ker_compHom_eq_relIndex f U.ker U.surj V.ker F hf hm,hd]
  exact (AddSubgroup.relIndex_map_map_of_injective _ _ ht).trans (ideal_index I hj)

def IdealMaps.of_lift (M : IdealMaps I A B) (hi : I ≠ ⊥)
    (h : IdealLift U V I (M.forward I.subtype)) : IntegralIsogeny E A B :=
  letI := M.add I.subtype
  M.isogeny hi (kernel_degree U V h)

end Colmez
