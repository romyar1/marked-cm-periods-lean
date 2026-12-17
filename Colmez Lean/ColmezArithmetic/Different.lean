import SharedLean.CM.TraceAxis
import ColmezArithmetic.Conductor

/-!
# The full axis and the different

This argument uses trace duality, independently of any local-generator
theorem. On the split Galois lattice the identity-axis ideal equals the
different, even in the presence of wild ramification.
-/
noncomputable section
open scoped Classical
open Finset SharedLean.CM New.Colmez NumberField Algebra
namespace Colmez

abbrev integerFamily (K : Type*) [Field K] [NumberField K] :=
  MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K)

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

private theorem trace_test {y : K}
    (hy : y ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K))
    {v : (K ≃ₐ[ℚ] K) → 𝓞 K} (hv : v ∈ typeLattice (integerFamily K)) :
    (∑ σ : K ≃ₐ[ℚ] K, (v σ : K) * σ y) ∈ (1 : Submodule (𝓞 K) K) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, rfl⟩ := hv
    change (∑ σ : K ≃ₐ[ℚ] K, σ (a : K) * σ y) ∈ _
    simp_rw [← map_mul]
    rw [← trace_eq_sum_automorphisms, mul_comm (a : K), Submodule.mem_one]
    obtain ⟨n, hn⟩ := Submodule.mem_traceDual.mp hy (a : K) (Submodule.mem_one.mpr ⟨a, rfl⟩)
    rw [traceForm_apply] at hn
    exact ⟨n, by rw [← hn, map_intCast]; exact (map_intCast (algebraMap ℚ K) n).symm⟩
  | zero => simp
  | add v w _ _ h k =>
    change (∑ σ : K ≃ₐ[ℚ] K, ((v σ : K) + (w σ : K)) * σ y) ∈ _
    rw [sum_congr rfl (fun σ _ => add_mul (v σ : K) (w σ : K) (σ y)), sum_add_distrib]
    exact add_mem h k
  | smul c v _ h =>
    change (∑ σ : K ≃ₐ[ℚ] K, (c : K) * (v σ : K) * σ y) ∈ _
    simp only [mul_assoc, ← mul_sum]
    exact Submodule.smul_mem (1 : Submodule (𝓞 K) K) c h

theorem full_axis_eq_different (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    eigenIdeal (integerFamily K) 1 (univ.erase 1) = differentIdeal ℤ (𝓞 K) := by
  ext x
  rw [mem_eigenIdeal, mem_different_iff]
  constructor
  · rintro ⟨v, hv, rfl, hz⟩ y hy
    have ht := trace_test hy hv
    rw [sum_eq_single_of_mem 1 (mem_univ _) (fun g hg h => by
      rw [hz g (mem_erase.mpr ⟨h, hg⟩)]
      simp)] at ht
    exact ht
  · intro h
    have he (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :=
      Submodule.mem_one.mp (h _ (integralBasis_dual_mem i))
    choose d hd using he
    let v := ∑ i, d i • conjVec (integerFamily K) (RingOfIntegers.basis K i)
    have coord (σ : K ≃ₐ[ℚ] K) : (v σ : K) = if σ = 1 then (x : K) else 0 := by
      change algebraMap (𝓞 K) K (v σ) = _
      dsimp only [v]
      rw [Finset.sum_apply, map_sum]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, hd]
      have e (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
          algebraMap (𝓞 K) K (conjVec (integerFamily K) (RingOfIntegers.basis K i) σ) =
            σ (integralBasis K i) := by rw [integralBasis_apply]; rfl
      simp_rw [e, mul_assoc, mul_comm ((integralBasis K).traceDual _) (σ _), ← mul_sum]
      have ho := traceDual_orthogonality (integralBasis K) σ 1
      simp only [AlgEquiv.one_apply] at ho
      rw [ho, mul_ite, mul_one, mul_zero]
    refine ⟨v, Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (conjVec_mem_typeLattice _ _)), ?_, ?_⟩
    · simpa using coord 1
    · intro σ hσ
      simpa [(mem_erase.mp hσ).1] using coord σ

end Colmez
