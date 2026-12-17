import ColmezArithmetic.GoodLocalMap

/-!
# Recovering the marked residue test from the residual homomorphism
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField IsLocalRing
open scoped Classical

attribute [local instance] periodPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

theorem residueFiber_of_reduction (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val)
    (τ ρ : E →ₐ[ℚ] K) (n : ℕ)
    (h : ∀ z : 𝓞 E, reductionAt p (ι.comp ρ.toRingHom) z =
      reductionAt p (ι.comp τ.toRingHom) z ^ (p.val ^ n)) :
    ρ ∈ residueFiber τ p ι n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z => ?_⟩
  have hz : residue (valRingCp p.val) (integralAt p (ι.comp ρ.toRingHom) z) =
      residue (valRingCp p.val) (integralAt p (ι.comp τ.toRingHom) z ^ (p.val ^ n)) := by
    rw [map_pow]
    exact h z
  have hh := (cp_residue_eq p _ _).mp hz
  change ‖UniformSpace.Completion.coeRingHom (ι (ρ z)) -
    UniformSpace.Completion.coeRingHom (ι (τ z)) ^ (p.val ^ n)‖ < 1 at hh
  rw [← map_pow,← map_sub] at hh
  rw [map_sub,map_pow]
  exact (PadicComplex.norm_extends p.val _).symm.trans_lt hh

end Colmez.Local.Good
