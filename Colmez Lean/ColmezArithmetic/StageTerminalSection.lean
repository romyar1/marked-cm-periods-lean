import ColmezArithmetic.StageOneVariable
import ColmezArithmetic.TerminalDifferential
import ColmezArithmetic.OrdinarySections

/-!
# The ordinary frame calculation at the terminal prime

The congruence for the selected prime excludes all the bad primes of
the bottom field. A translated section in an integral frame gives the
rank-one input after any unit change of the marked tangent directions.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM MvPowerSeries
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (l : s.Levels)

theorem terminal_good : ¬l.N ∣ a.Q := by
  have h : a.Q ∣ levelModulus (discr a.F).natAbs a.Q x :=
    (dvd_mul_left _ _).trans (dvd_pow_self _ (by positivity))
  intro he
  have ht : l.N % l.N = 1 % l.N := l.terminal.congruent.of_dvd (he.trans h)
  rw [Nat.mod_self,Nat.mod_eq_of_lt l.terminal.prime.one_lt] at ht
  contradiction

theorem terminal_odd : ¬l.N ∣ 2 :=
  letI := a.t
  fun h => s.terminal_good l (h.trans a.refined.two_dvd)

variable [WeilData s.L] [Fact l.N.Prime]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℂ)

def TerminalSection : Prop :=
  ∀ ι : ℂ ≃+* PadicAlgCl l.N,
    letI : PadicPlace l.N := ⟨complexToCp ι⟩
    ∀ z : 𝔸f s.L, (fun _ : Unit => z) ∈ localPeriods Unit l.N (halfClear (weightPlaces s.L ι) l.N) →
      ∃ u : InfinitePlace s.L → ℂ, (∀ i, ‖ιₚ (u i)‖ = 1) ∧
        s.SmoothSection M B (s.terminal l) (ι.toRingHom.comp σ) (fun i : InfinitePlace s.L × Unit => i.1)
          (((stdSpace s.L Unit).jetSeriesPi (fun i => u i * s.direction M B g σ i)
            (primitive s.L c z)).map ιₚ)

set_option maxHeartbeats 950000 in
theorem derivatives_of_section (h : s.TerminalSection l M B g σ c) :
    s.TerminalDerivatives l M B g σ c := by
  intro ι
  let : PadicPlace l.N := ⟨complexToCp ι⟩
  intro z hz
  obtain ⟨u,hu,hs⟩ := h ι z hz
  have hm := s.smooth_section_mem M B (s.terminal l) (ι.toRingHom.comp σ)
    (fun i : InfinitePlace s.L × Unit => i.1) (s.terminal_good l) hs
  rw [jetSeriesPi_mul_eq_rescale] at hm
  exact monomials_of_units (u := fun i => u i.1) (fun i => hu i.1)
    (monomials_of_section (s.terminal_odd l) hm)

end Colmez.ChosenBottom.Stage
