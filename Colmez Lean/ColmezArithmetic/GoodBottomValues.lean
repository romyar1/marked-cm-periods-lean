import ColmezArithmetic.GoodModelRadius

/-!
# The Rosati conjugate and the norm of a bottom-field multiplier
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

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I : Type} (e : I ≃ InfinitePlace s.L)

def bottomScalar (v : 𝓞 a.F) : 𝓞 s.L :=
  RingOfIntegers.mapRingHom (algebraMap a.F s.L) v

omit [IsGalois ℚ K] in
theorem bottom_action_values (v : 𝓞 a.F) :
    s.integerAction M B p ι e (s.bottomScalar v) = s.bottomAction M B p ι e v ∧
    (fun i => s.dualValueAt M B p ι (e i) (s.bottomScalar v)) =
      s.bottomAction M B p ι e (star v) := by
  constructor
  · funext i
    rw [bottomAction,bottomEmbedding,s.bottomLabel_restrict]
    rfl
  funext i
  rw [bottomAction,bottomEmbedding,s.bottomLabel_restrict]
  change (s.restricted M B p ι ((s.label M (e i)) (star (algebraMap a.F s.L v.val))) : ℂ_[p.val]) =
    (s.restricted M B p ι ((s.label M (e i)) (algebraMap a.F s.L (star v.val))) : ℂ_[p.val])
  rw [← map_star_CM]

omit [IsGalois ℚ K] in
theorem bottom_action_bounded (v : 𝓞 a.F) : Bounded (s.bottomAction M B p ι e v) := by
  intro i
  rw [bottomAction,PadicComplex.norm_extends]
  exact norm_le_one_of_isIntegral (s.bottomEmbedding M B p ι _) v.property

omit [IsGalois ℚ K] in
theorem bottom_action_norm {v : 𝓞 a.F} {n : ℕ} (h : v * star v = (n : 𝓞 a.F)) :
    s.bottomAction M B p ι e (star v) * s.bottomAction M B p ι e v = n := by
  funext i
  let ρ : 𝓞 a.F →+* ℂ_[p.val] :=
    (UniformSpace.Completion.coeRingHom.comp (s.bottomEmbedding M B p ι (s.bottomBlock (e i)))).comp
      (algebraMap (𝓞 a.F) a.F)
  change ρ (star v) * ρ v = n
  rw [mul_comm,← map_mul,h,map_natCast]

end Colmez.ChosenBottom.Stage
