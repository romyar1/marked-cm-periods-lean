import ColmezArithmetic.Betti
import SharedLean.CM.BettiLattice
import SharedLean.CM.TraceGenerator

/-!
# Trace-dual rational cycles

Every nonzero vector of the integral period lattice generates its
rational span under the CM field. The finite orbit index clears the
denominators of its trace-dual generator in the dual period lattice.
-/
noncomputable section
open SharedLean.CM NumberField Module ERH.Colmez
open scoped Classical
namespace Colmez
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι]

theorem rational_dual_cycle {τ : ι → E →ₐ[ℚ] ℂ} {Λ : Submodule ℤ (ι → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (ht : Function.Bijective (pairedEmbeddings τ))
    (h : StablePeriods τ Λ) {v : ι → ℂ} (hv : v ∈ Λ) (hn : v ≠ 0) :
    (∀ x : E, hodgePeriodPairing ι (traceGenerator v) (fun i => τ i x * v i) =
      (Algebra.trace ℚ E x : ℝ)) ∧
    ∃ N : ℕ, 0 < N ∧ N • traceGenerator v ∈ (hodgePeriodPairing ι).dualSubmodule Λ := by
  have hd : 2 * Fintype.card ι = finrank ℚ E := by
    have he := Fintype.card_congr (Equiv.ofBijective _ ht)
    rwa [Fintype.card_sum, ← two_mul, AlgHom.card] at he
  have he (x : E) : hodgePeriodPairing ι (traceGenerator v) (fun i => τ i x * v i) =
      (Algebra.trace ℚ E x : ℝ) := trace_of_coordinates ht (h.all_nonzero hd hv hn) x
  obtain ⟨N,hN,ho⟩ := h.orbit hd hv hn
  refine ⟨he,N,hN,?_⟩
  intro u hu
  obtain ⟨a,ha⟩ := ho u hu
  obtain ⟨m,hm⟩ := trace_integral a
  apply Submodule.mem_one.mpr
  refine ⟨m, ?_⟩
  rw [map_nsmul, LinearMap.smul_apply, ← map_nsmul, ← ha, he]
  exact hm

end Colmez
