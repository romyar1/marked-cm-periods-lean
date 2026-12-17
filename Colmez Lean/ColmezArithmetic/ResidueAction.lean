import SharedLean.CM.CyclicAction
import SharedLean.CM.LocalGenerator
import SharedLean.CM.PrimePowers
import Lib.General.LinearAlgebra.BlockCyclicOfIdeals
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Subrepresentations of the reduced de Rham lattice

For the integers of a number field acting on a vector space of
positive residue characteristic, cyclicity passes to every invariant
subspace. The residue field need not split the primes. In particular
one can use a Hodge inclusion even at a wildly ramified prime.
-/
noncomputable section
open SharedLean.CM New.Colmez NumberField Module
open scoped Classical
namespace Colmez
variable {E k V W : Type} [Field E] [NumberField E] [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : 𝓞 E →+* End k V} {σ : 𝓞 E →+* End k W}
    {n : ℕ} (hn : n ≠ 0) (hk : (n : k) = 0)
include hn hk

theorem cyclic_of_transpose (h : CyclicAction (transposeAction ρ)) : CyclicAction ρ := by
  let I := Ideal.span {(n : 𝓞 E)}
  have hi : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn)
  obtain ⟨N,hN,hle⟩ := primeDivisors_bound hi
  refine exists_cyclic_of_dual_cyclic_mod_primes ρ (fun w : ↥(primeDivisors I) => w.val)
    N hN (primeDivisors_coprime hi N) ?_ ?_ ?_
  · intro x hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (hle hx)
    rw [hb, map_mul, map_natCast, ← map_natCast (algebraMap k (End k V)), hk, map_zero, zero_mul]
  · intro w
    obtain ⟨hw,hw0⟩ := primeDivisor_maximal hi w.prop
    have := Ring.HasFiniteQuotients.finiteQuotient hw0
    obtain ⟨a,ha⟩ := exists_local_generator hw0
    exact ⟨a,ha N⟩
  · intro _
    obtain ⟨ξ,hξ⟩ := h
    exact ⟨ξ,hξ.ge.trans le_sup_left⟩

theorem cyclic_transpose (h : CyclicAction ρ) : CyclicAction (transposeAction ρ) :=
  cyclic_of_transpose hn hk h.bidual

theorem cyclic_invariant_subspace (h : CyclicAction σ)
    (f : V →ₗ[k] W) (hf : Function.Injective f)
    (he : ∀ a v, f (ρ a v) = σ a (f v)) : CyclicAction ρ :=
  cyclic_of_transpose hn hk ((cyclic_transpose hn hk h).restrictDual f hf he)

end Colmez
