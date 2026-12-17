import SharedLean.CM.PeriodModule
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Real span of a period orbit in a complex subspace

The integral diagonal orbit is discrete in the smaller space because
its injective image lies in the ambient lattice. Comparing ranks then
shows that it spans the whole smaller space.
-/
noncomputable section
open NumberField Module Submodule Topology
open scoped Classical
namespace SharedLean.CM
variable {E I J : Type*} [Field E] [NumberField E] [Fintype I]

theorem discrete_comap_periods (f : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (hf : Function.Injective f) (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ] :
    DiscreteTopology (Λ.comap (f.restrictScalars ℤ)) := by
  let Δ := Λ.comap (f.restrictScalars ℤ)
  have h := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hf)).isEmbedding
  have h' : IsEmbedding (fun v : Δ => f v.val) := h.comp IsEmbedding.subtypeVal
  exact (h'.codRestrict (Λ : Set (J → ℂ)) (fun v => v.property)).discreteTopology

theorem coords_span (τ : I → E →ₐ[ℚ] ℂ) (hd : 2 * Fintype.card I = finrank ℚ E)
    (Δ : Submodule ℤ (I → ℂ)) [DiscreteTopology Δ]
    (ho : ∀ a : 𝓞 E, coords τ a ∈ Δ) :
    span ℝ (Set.range fun a : 𝓞 E => coords τ a) = ⊤ := by
  let d : 𝓞 E →ₗ[ℤ] (I → ℂ) := AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun a => coords τ a) (fun a b => funext fun i => map_add (τ i) (a : E) (b : E))
  have hpos := finrank_pos (R := ℚ) (M := E)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hinj : Function.Injective d :=
    fun _ _ h => RingOfIntegers.ext ((τ i).injective (congrFun h i))
  have hs : span ℤ (Set.range d) = LinearMap.range d := by
    change span ℤ ((LinearMap.range d) : Set (I → ℂ)) = _
    exact span_eq _
  have hle : span ℤ (Set.range d) ≤ Δ := span_le.mpr (by
    rintro _ ⟨a,rfl⟩
    exact ho a)
  have hdis : DiscreteTopology (span ℤ (Set.range d)) :=
    (IsEmbedding.inclusion (show (span ℤ (Set.range d) : Set (I → ℂ)) ⊆ Δ from hle)).discreteTopology
  apply Submodule.eq_top_of_finrank_eq
  change Set.finrank ℝ (Set.range d) = _
  rw [Real.finrank_eq_int_finrank_of_discrete hdis,Set.finrank,hs,
    LinearMap.finrank_range_of_inj hinj,RingOfIntegers.rank,← hd,finrank_pi_fintype]
  simp [Complex.finrank_real_complex,mul_comm]

end SharedLean.CM
