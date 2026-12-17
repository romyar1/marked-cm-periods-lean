import ColmezArithmetic.TerminalBalanced
import ColmezArithmetic.StageWindow

/-!
# Choosing the terminal multiplier in the bottom CM field

Complete splitting descends to the bottom. Every marked embedding
restricts to a marked embedding there, so the adjoint remains a unit
in all the directions used in the lift.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (l : s.Levels) [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)

theorem bottom_clearer :
    ∃ (δ : 𝓞 a.F) (m : ℕ), l.N.Coprime m ∧
      let z := algebraMap (𝓞 a.F) (𝓞 s.L) δ
      z * star z = ((l.N * m : ℕ) : 𝓞 s.L) ^ 2 ∧
        ∀ i : InfinitePlace s.L, ‖ι (Φ i (star (z : s.L)))‖ = 1 := by
  let := a.t
  have hs := SplitsCompletely.of_algHom l.terminal.prime (algebraMap a.F s.L).toRatAlgHom
    l.terminal.stageSplit
  obtain ⟨δ,m,hm,hd,hu⟩ := balanced_half ι hs
  have he : star (algebraMap (𝓞 a.F) (𝓞 s.L) δ) =
      algebraMap (𝓞 a.F) (𝓞 s.L) (star δ) := by
    apply RingOfIntegers.ext
    exact (map_star_CM (algebraMap a.F s.L) (δ : a.F)).symm
  refine ⟨δ,m,hm,?_,?_⟩
  · rw [he,← map_mul,hd,map_pow,map_natCast]
  · intro i
    obtain ⟨v,hv⟩ := s.induced i
    have ht := hu v
    rw [← hv] at ht
    rw [← coe_star_ringOfIntegers,he]
    exact ht

end Colmez.ChosenBottom.Stage
