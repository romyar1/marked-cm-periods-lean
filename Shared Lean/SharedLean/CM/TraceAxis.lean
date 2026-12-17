import SharedLean.CM.Discriminant
import Mathlib.FieldTheory.Galois.Basic

/-! Orthogonality of conjugate bases, and the different as the annihilator
of denominators of the trace-dual lattice. -/
noncomputable section
open scoped Classical nonZeroDivisors
open Finset Module Algebra NumberField
namespace SharedLean.CM

theorem traceDual_orthogonality {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] [Fintype ι] [DecidableEq ι]
    (b : Basis ι F L) (σ τ : L ≃ₐ[F] L) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  let e : ι ≃ (L ≃ₐ[F] L) := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis b, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card])
  let A : Matrix ι (L ≃ₐ[F] L) L := Matrix.of fun i g => g (b.traceDual i)
  let B : Matrix (L ≃ₐ[F] L) ι L := Matrix.of fun g i => g (b i)
  have h : A * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, ← map_mul, ← trace_eq_sum_automorphisms,
      Basis.trace_traceDual_mul, Matrix.one_apply, apply_ite (algebraMap F L), map_zero, map_one,
      @eq_comm ι j i]
  have h' := congrArg (fun M : Matrix (L ≃ₐ[F] L) (L ≃ₐ[F] L) L => M σ τ)
    ((Matrix.mul_eq_one_comm_of_equiv e).mp h)
  simpa only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply] using h'

variable {K : Type*} [Field K] [NumberField K]

theorem integer_aut_faithful (K : Type*) [Field K] [NumberField K] :
    FaithfulSMul (K ≃ₐ[ℚ] K) (𝓞 K) where
  eq_of_smul_eq_smul := by
    intro g h he
    have hgh : g.toAlgHom.toRingHom = h.toAlgHom.toRingHom := by
      apply IsLocalization.ringHom_ext (𝓞 K)⁰
      exact RingHom.ext fun a => congrArg (fun x : 𝓞 K => (x : K)) (he a)
    ext x
    exact RingHom.congr_fun hgh x

theorem mem_different_iff (x : 𝓞 K) :
    x ∈ differentIdeal ℤ (𝓞 K) ↔
      ∀ y ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K),
        (x : K) * y ∈ (1 : Submodule (𝓞 K) K) := by
  rw [← Submodule.mem_div_iff_forall_mul_mem, ← coeSubmodule_differentIdeal ℤ ℚ,
    IsLocalization.mem_coeSubmodule]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, he⟩ => (Subtype.ext he : z = x) ▸ hz⟩

theorem integralBasis_dual_mem (i : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (integralBasis K).traceDual i ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by
  have h : (1 : Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (integralBasis K)) := by
    ext x
    change x ∈ (1 : Submodule (𝓞 K) K) ↔ _
    rw [Submodule.mem_one, mem_span_integralBasis]
    rfl
  change _ ∈ (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K)).restrictScalars ℤ
  rw [Submodule.traceDual_span_of_basis ℤ _ (integralBasis K) h]
  exact Submodule.subset_span ⟨i, rfl⟩

end SharedLean.CM
