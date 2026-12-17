import SharedLean.CM.BettiLattice
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# The fractional ideal of a CM period lattice

The finite index of a single integral orbit clears all denominators.
Two choices of the period vector give an ideal contained in the ring
of integers and a fractional ideal containing the ring of integers.
-/
noncomputable section
open NumberField Module FractionalIdeal
open scoped nonZeroDivisors Classical
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [NumberField E]

def periodMap (τ : ι → E →ₐ[ℚ] ℂ) (v : ι → ℂ) : E →+ (ι → ℂ) where
  toFun a i := τ i a * v i
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]

variable {τ : ι → E →ₐ[ℚ] ℂ} {Λ : Submodule ℤ (ι → ℂ)} {v : ι → ℂ}

theorem periodMap_injective (τ : ι → E →ₐ[ℚ] ℂ) (hv : v ≠ 0) :
    Function.Injective (periodMap τ v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact fun _ _ h => (τ i).injective (mul_right_cancel₀ hi (congrFun h i))

def PeriodBasis (τ : ι → E →ₐ[ℚ] ℂ) (Λ : Submodule ℤ (ι → ℂ)) (v : ι → ℂ)
    (J : FractionalIdeal (𝓞 E)⁰ E) : Prop :=
  (∀ i, v i ≠ 0) ∧ ∀ w, w ∈ Λ ↔ ∃ a ∈ J, periodMap τ v a = w

theorem StablePeriods.basis_of_cover (h : StablePeriods τ Λ) (hv : v ≠ 0) (hn : ∀ i, v i ≠ 0)
    {d : ℕ} (hd : d ≠ 0)
    (hc : ∀ w ∈ Λ, ∃ a : 𝓞 E, periodMap τ v a = d • w) :
    ∃ J : FractionalIdeal (𝓞 E)⁰ E, PeriodBasis τ Λ v J ∧
      (∀ a : E, a ∈ J ↔ periodMap τ v a ∈ Λ) ∧
      ∀ a ∈ J, ∃ b : 𝓞 E, (b : E) = d * a := by
  let P := periodMap τ v
  let M : Submodule (𝓞 E) E :=
    { carrier := {a | P a ∈ Λ}
      zero_mem' := by change P 0 ∈ Λ; rw [map_zero]; exact Λ.zero_mem
      add_mem' := fun {a b} ha hb => by
        change P (a + b) ∈ Λ
        rw [map_add]
        exact Λ.add_mem ha hb
      smul_mem' := fun r a ha => by
        have he : P (r • a) = fun i => τ i (r : E) * P a i := by
          ext i
          change τ i (r • a) * v i = τ i (r : E) * (τ i a * v i)
          rw [Algebra.smul_def,map_mul,mul_assoc]
        change P (r • a) ∈ Λ
        rw [he]
        exact h r _ ha }
  have hb (a) (ha : a ∈ M) : ∃ b : 𝓞 E, (b : E) = d * a := by
    obtain ⟨b,hb⟩ := hc _ (show P a ∈ Λ from ha)
    refine ⟨b,periodMap_injective τ hv (hb.trans ?_)⟩
    ext i
    change d • (τ i a * v i) = τ i (d * a) * v i
    rw [nsmul_eq_mul,map_mul,map_natCast,mul_assoc]
  have hm : IsFractional (𝓞 E)⁰ M := by
    refine ⟨(d : 𝓞 E),mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd),?_⟩
    intro a ha
    obtain ⟨b,hb⟩ := hb a ha
    refine ⟨b,?_⟩
    rw [Algebra.smul_def,map_natCast]
    exact hb
  refine ⟨⟨M,hm⟩,⟨hn,fun w => ⟨fun hw => ?_,?_⟩⟩,fun _ => Iff.rfl,hb⟩
  · obtain ⟨a,ha⟩ := hc w hw
    have he : P ((a : E) / d) = w := by
      ext i
      have hi := congrFun ha i
      change τ i (a : E) * v i = d • w i at hi
      change τ i ((a : E) / d) * v i = w i
      rw [map_div₀,map_natCast,div_mul_eq_mul_div,hi,nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd)]
    exact ⟨_,show P ((a : E) / d) ∈ Λ from he.symm ▸ hw,he⟩
  · rintro ⟨a,ha,rfl⟩
    exact ha

end SharedLean.CM
