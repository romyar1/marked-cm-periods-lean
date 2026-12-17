import ColmezArithmetic.GoodBottomValues

/-!
# Lifting the cleared CM multiplier from the bottom field
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

omit [IsGalois ℚ K] in
theorem bottom_adjoint (v : 𝓞 a.F) :
    star (algebraMap (𝓞 a.F) (𝓞 s.L) v) = algebraMap (𝓞 a.F) (𝓞 s.L) (star v) := by
  apply RingOfIntegers.ext
  exact (map_star_CM (algebraMap a.F s.L) (v : a.F)).symm

omit [IsGalois ℚ K] in
theorem bottom_dilation (v : 𝓞 a.F) (d : ℕ) :
    s.bottomScalar ((d : 𝓞 a.F) * star v) =
      (d : 𝓞 s.L) * star (algebraMap (𝓞 a.F) (𝓞 s.L) v) := by
  rw [s.bottom_adjoint,← map_natCast (algebraMap (𝓞 a.F) (𝓞 s.L)),← map_mul]
  rfl

omit [IsGalois ℚ K] in
theorem bottom_dilation_norm (v : 𝓞 a.F) {m : ℕ}
    (hv : algebraMap (𝓞 a.F) (𝓞 s.L) v * star (algebraMap (𝓞 a.F) (𝓞 s.L) v) = m)
    (d : ℕ) :
    let β := (d : 𝓞 a.F) * star v
    β * star β = ((d^2 * m : ℕ) : 𝓞 a.F) ∧
      star (s.bottomScalar β) * s.bottomScalar β = ((d^2 * m : ℕ) : 𝓞 s.L) := by
  have hi : Function.Injective (algebraMap (𝓞 a.F) (𝓞 s.L)) := by
    intro c b h
    apply RingOfIntegers.ext
    exact (algebraMap a.F s.L).injective (congrArg (fun x : 𝓞 s.L => (x : s.L)) h)
  have hv' : v * star v = m := by
    apply hi
    rw [map_natCast,map_mul,← s.bottom_adjoint,hv]
  dsimp only
  constructor
  · rw [star_mul,star_star,star_natCast,Nat.cast_mul,Nat.cast_pow,← hv']
    ring
  rw [s.bottom_dilation,star_mul,star_star,star_natCast,Nat.cast_mul,Nat.cast_pow,← hv]
  ring

end Colmez.ChosenBottom.Stage
