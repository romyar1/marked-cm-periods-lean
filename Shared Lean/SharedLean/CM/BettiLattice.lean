import SharedLean.CM.TracePeriods
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# The integral orbit of a CM period

A nonzero period generates the rational homology. More precisely the
orbit of a single integral period under the full ring of integers has
finite index in the lattice. Its projections to every label are nonzero.
-/
noncomputable section
open NumberField Module Submodule
open scoped Classical
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]

def StablePeriods (τ : ι → E →ₐ[ℚ] ℂ) (Λ : Submodule ℤ (ι → ℂ)) : Prop :=
  ∀ (a : 𝓞 E) (v : ι → ℂ), v ∈ Λ → (fun i => τ i (a : E) * v i) ∈ Λ

variable {τ : ι → E →ₐ[ℚ] ℂ} {Λ : Submodule ℤ (ι → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem period_coordinate (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (i : ι) : ∃ v ∈ Λ, v i ≠ 0 := by
  by_contra! h
  have hle : span ℝ (Λ : Set (ι → ℂ)) ≤ LinearMap.ker (LinearMap.proj i : (ι → ℂ) →ₗ[ℝ] ℂ) :=
    span_le.mpr fun x hx => h x hx
  rw [IsZLattice.span_top] at hle
  have h0 : (1 : ι → ℂ) i = 0 := hle (show (1 : ι → ℂ) ∈ (⊤ : Submodule ℝ (ι → ℂ)) from trivial)
  exact one_ne_zero h0

theorem StablePeriods.orbit (h : StablePeriods τ Λ)
    (hd : 2 * Fintype.card ι = finrank ℚ E) {v : ι → ℂ} (hv : v ∈ Λ) (hn : v ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ u ∈ Λ, ∃ a : 𝓞 E, (fun i => τ i (a : E) * v i) = N • u := by
  let f : 𝓞 E →ₗ[ℤ] Λ := AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun a => (⟨_, h a v hv⟩ : Λ)) (fun a b => by
      apply Subtype.ext
      funext i
      change τ i ((a + b : 𝓞 E) : E) * v i = τ i a * v i + τ i b * v i
      change τ i ((a : E) + (b : E)) * v i = _
      rw [map_add,add_mul])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hinj : Function.Injective f := by
    intro a b hab
    exact RingOfIntegers.ext ((τ i).injective
      (mul_right_cancel₀ hi (congrFun (congrArg Subtype.val hab) i)))
  have hr : finrank ℤ (LinearMap.range f) = finrank ℤ Λ := by
    rw [LinearMap.finrank_range_of_inj hinj, RingOfIntegers.rank, ZLattice.rank ℝ, ← hd,
      finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have := finiteQuotientOfFreeOfRankEq _ hr
  let := Fintype.ofFinite (Λ ⧸ LinearMap.range f)
  refine ⟨Fintype.card (Λ ⧸ LinearMap.range f), Fintype.card_pos, ?_⟩
  intro u hu
  have hm : Fintype.card (Λ ⧸ LinearMap.range f) • (⟨u,hu⟩ : Λ) ∈ LinearMap.range f := by
    rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_smul]
    exact card_nsmul_eq_zero
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,congrArg Subtype.val ha⟩

theorem StablePeriods.all_nonzero (h : StablePeriods τ Λ)
    (hd : 2 * Fintype.card ι = finrank ℚ E) {v : ι → ℂ} (hv : v ∈ Λ)
    (hn : v ≠ 0) (i : ι) : v i ≠ 0 := by
  obtain ⟨N,hN,ho⟩ := h.orbit hd hv hn
  obtain ⟨u,hu,hi⟩ := period_coordinate Λ i
  obtain ⟨a,ha⟩ := ho u hu
  have he := congrFun ha i
  intro hz
  simp [hz, nsmul_eq_mul, hi, hN.ne'] at he

end SharedLean.CM
