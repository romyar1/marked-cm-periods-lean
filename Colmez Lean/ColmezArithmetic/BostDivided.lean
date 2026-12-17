import ColmezArithmetic.SeparationWeilRatio
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A fractional scalar preserving a finite section lattice is integral
-/

noncomputable section
namespace Colmez.Vacuum

open New NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical

private theorem dvd_of_preserves {R V : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup V] [Module R V] [Module.Projective R V] [Nontrivial V]
    {a d : R} (h : ∀ s : V, ∃ w : V, d • w = a • s) : d ∣ a := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero R hv
  let I : Ideal R := f.range
  have hi : I ≠ 0 := by
    intro hz
    have hm : f v ∈ I := ⟨v,rfl⟩
    rw [hz] at hm
    exact hf hm
  have hs : I * Ideal.span {a} ≤ I * Ideal.span {d} := by
    intro u hu
    obtain ⟨z,⟨s,rfl⟩,rfl⟩ := Ideal.mem_mul_span_singleton.mp hu
    obtain ⟨w,hw⟩ := h s
    refine Ideal.mem_mul_span_singleton.mpr ⟨f w,⟨w,rfl⟩,?_⟩
    simpa only [map_smul,smul_eq_mul,mul_comm d,mul_comm a] using congrArg f hw
  have he : Ideal.span {a} ⊔ Ideal.span {d} = Ideal.span {d} :=
    mul_left_cancel₀ hi (by rw [Ideal.mul_sup,sup_eq_right.mpr hs])
  exact Ideal.mem_span_singleton.mp ((sup_eq_right.mp he) (Ideal.subset_span rfl))

variable {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] {I : Type} (M : LineBundle A.left I)

include M in
theorem SectionLine.dvd_of_preserves_sections (σ : K →+* ℂ)
    [Nontrivial (M.H0 (𝓞 K))] [Module.Finite (𝓞 K) (M.H0 (𝓞 K))]
    {a d : 𝓞 K} (h : ∀ s : M.H0 (𝓞 K), ∃ w : M.H0 (𝓞 K), d • w = a • s) : d ∣ a := by
  have : Module.IsTorsionFree (𝓞 K) (M.H0 (𝓞 K)) :=
    Module.IsTorsionFree.of_smul_eq_zero fun r t e =>
      or_iff_not_imp_left.mpr fun hr => SectionLine.cancel σ r hr (e.trans (smul_zero r).symm)
  have : Module.FinitePresentation (𝓞 K) (M.H0 (𝓞 K)) :=
    Module.finitePresentation_of_finite (𝓞 K) (M.H0 (𝓞 K))
  have : Module.Projective (𝓞 K) (M.H0 (𝓞 K)) := Module.Flat.projective_of_finitePresentation
  exact dvd_of_preserves (V := M.H0 (𝓞 K)) h

end Colmez.Vacuum
