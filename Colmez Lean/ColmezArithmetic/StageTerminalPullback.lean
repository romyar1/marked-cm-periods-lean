import ColmezArithmetic.StageTerminalSection
import ColmezArithmetic.StageBottomClear
import ColmezArithmetic.TerminalGlobalShift

/-!
# Reduction to a pullback of the theta line by a bottom integer

Choose the bottom multiplier independently of the displacement. The
arithmetic argument supplies its square norm, the local period
condition and the unit adjoint. The remaining input is the translated
section of the pulled-back line in an integral frame.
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

variable [WeilData s.L] [Fact l.N.Prime]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℂ)


def TerminalPullback : Prop :=
  ∀ ι : ℂ ≃+* PadicAlgCl l.N,
    letI : PadicPlace l.N := ⟨complexToCp ι⟩
    ∀ (δ : 𝓞 a.F) (m : ℕ), l.N.Coprime m →
      let b := algebraMap (𝓞 a.F) (𝓞 s.L) δ
      b * star b = ((l.N * m : ℕ) : 𝓞 s.L) ^ 2 →
      ∀ z : 𝔸f s.L, (fun _ : Unit => z) ∈ localPeriods Unit l.N
          (algebraMap s.L (𝔸f s.L) (b : s.L)) →
        s.SmoothSection M B (s.terminal l) (ι.toRingHom.comp σ) (fun i : InfinitePlace s.L × Unit => i.1)
          (((stdSpace s.L Unit).jetSeriesPi (fun i => Φ i (star (b : s.L)) * s.direction M B g σ i)
            (primitive s.L c z)).map ιₚ)

set_option maxHeartbeats 950000 in
theorem section_of_pullback (h : s.TerminalPullback l M B g σ c) :
    s.TerminalSection l M B g σ c := by
  intro ι
  let : PadicPlace l.N := ⟨complexToCp ι⟩
  obtain ⟨δ,m,hm,hn,hu⟩ := s.bottom_clearer l ι
  let b := algebraMap (𝓞 a.F) (𝓞 s.L) δ
  intro z hz
  refine ⟨fun i => Φ i (star (b : s.L)),fun i => ?_,h ι δ m hm hn z (global_period ι hn hu hz)⟩
  change ‖complexToCp ι (Φ i (star (b : s.L)))‖ = 1
  simpa [complexToCp] using hu i

end Colmez.ChosenBottom.Stage
