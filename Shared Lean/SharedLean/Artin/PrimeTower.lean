import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Sums over the primes in a tower of number fields
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace SharedLean.Artin
variable {F K V : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [AddCommMonoid V] {q : Ideal ℤ} [q.IsMaximal]

theorem primesOver_fiber (hq : q ≠ ⊥) {w : Ideal (𝓞 F)} [w.IsPrime] [w.LiesOver q] :
    {W ∈ IsDedekindDomain.primesOverFinset q (𝓞 K) | W.under (𝓞 F) = w} = IsDedekindDomain.primesOverFinset w (𝓞 K) := by
  have hw := Ideal.ne_bot_of_liesOver_of_ne_bot hq w
  have := (inferInstance : w.IsPrime).isMaximal hw
  ext W
  rw [mem_filter, IsDedekindDomain.mem_primesOverFinset_iff hq, IsDedekindDomain.mem_primesOverFinset_iff hw]
  constructor
  · rintro ⟨⟨hW,_⟩,h⟩
    exact ⟨hW, ⟨h.symm⟩⟩
  · rintro ⟨hW,hover⟩
    exact ⟨⟨hW, Ideal.LiesOver.trans W w q⟩, (Ideal.over_def W w).symm⟩

theorem sum_primes_tower (F : Type*) [Field F] [NumberField F] [Algebra F K]
    (hq : q ≠ ⊥) (f : Ideal (𝓞 K) → V) :
    ∑ W ∈ IsDedekindDomain.primesOverFinset q (𝓞 K), f W =
      ∑ w ∈ IsDedekindDomain.primesOverFinset q (𝓞 F), ∑ W ∈ IsDedekindDomain.primesOverFinset w (𝓞 K), f W := by
  have hm : ∀ W ∈ IsDedekindDomain.primesOverFinset q (𝓞 K), W.under (𝓞 F) ∈ IsDedekindDomain.primesOverFinset q (𝓞 F) := by
    intro W hW
    obtain ⟨hp,ho⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hq _).mp hW
    exact (IsDedekindDomain.mem_primesOverFinset_iff hq _).mpr ⟨inferInstance, Ideal.LiesOver.tower_bot W _ q⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hp,ho⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hq _).mp hw
  rw [primesOver_fiber hq]

end SharedLean.Artin
