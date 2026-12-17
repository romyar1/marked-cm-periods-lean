import ColmezArithmetic.GoodRowCoefficients

/-!
# Interpolation over actual Frobenius fibres in a splitting field
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Finset
open scoped Classical
attribute [local instance] periodPrime

variable {E K I : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (p : Nat.Primes) (φ : K →+* PadicAlgCl p.val) (τ : E →ₐ[ℚ] K) (σ : I → E →ₐ[ℚ] K)

theorem frobenius_coefficients (S : Finset I) (n : ℕ)
    (hw : ∀ i ∈ S, placeOfEmb (φ.comp (σ i).toRingHom) = placeOfEmb (φ.comp τ.toRingHom))
    (hr : ∀ i ∈ S, σ i ∈ residueFiber τ p φ n)
    {z : 𝓞 E} (hz : z ∈ (placeOfEmb (φ.comp τ.toRingHom)).asIdeal)
    (hz' : z ∉ (placeOfEmb (φ.comp τ.toRingHom)).asIdeal ^ 2)
    (x : 𝓞 E) :
    ∃ c : Fin S.card → valRingCp p.val, ∀ i ∈ S,
      (φ (σ i x) : ℂ_[p.val]) = ∑ k, (c k : ℂ_[p.val]) * (φ (σ i z) : ℂ_[p.val]) ^ k.val := by
  refine row_coefficients p (φ.comp τ.toRingHom) (fun i => φ.comp (σ i).toRingHom)
    S n (fun a i => φ (σ i a)) (fun _ _ => rfl) hw ?_ hz hz' x
  intro i hi a
  have hh := (mem_filter.mp (hr i hi)).2 a
  rw [map_sub,map_pow] at hh
  exact hh

end Colmez.Local.Good
