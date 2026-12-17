import ColmezArithmetic.TerminalComparison
import ColmezArithmetic.GoodPoweredCell
import ColmezArithmetic.StageTerminalPullback

/-!
# Integral pullbacks in a power of the principal frame

At the terminal prime the field comparison need only hold on a
countable set, even when no common field of definition is known for the
Taylor coefficients. This allows use of a complex analytic identity in
the original principal frame.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Local.FrameReading HodgeChart MvPowerSeries Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ h)

attribute [local instance] Colmez.ChosenBottom.Stage.rayPrime
open Local.Good Local.Ordinary

set_option maxHeartbeats 600000 in
theorem smoothSection_of_germ (p : Nat.Primes) (ι : ℂ ≃+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    {i : P.I} (hi : P.IntegralOpen p (ι.toRingHom.comp σ) i) (N : ℕ)
    {V : MvPowerSeries I ℂ}
    (hv : AnalyticCell (fun w => P.point (P.argument e w))
        (fun w => ((P.value 0 i)⁻¹ * P.value (P.argument e w) i) ^ N)
        (ofHom (integralAt p (ι.toRingHom.comp σ))) V) :
    s.SmoothSection M B p (ι.toRingHom.comp σ) e (MvPowerSeries.map (complexToCp ι) V) := by
  obtain ⟨ξ,hξ,he⟩ := comparison_germ σ p ι V
  have hs := P.smoothSection_of_analyticCell p (ι.toRingHom.comp σ) e ξ hξ hj hi N hv
  rw [he] at hs
  exact hs

def forgetUnit (L : Type) [Field L] [NumberField L] :
    InfinitePlace L × Unit ≃ InfinitePlace L :=
  ⟨Prod.fst,fun v => (v,()),fun _ => rfl,fun _ => rfl⟩

variable (l : s.Levels) [Fact l.N.Prime]

set_option maxHeartbeats 900000 in
def TerminalCells : Prop :=
  ∀ ι : ℂ ≃+* PadicAlgCl l.N,
    letI : PadicPlace l.N := ⟨complexToCp ι⟩
    ∀ (δ : 𝓞 a.F) (m : ℕ), l.N.Coprime m →
      let b := algebraMap (𝓞 a.F) (𝓞 s.L) δ
      b * star b = ((l.N * m : ℕ) : 𝓞 s.L) ^ 2 →
      ∀ z : 𝔸f s.L, (fun _ : Unit => z) ∈ localPeriods Unit l.N
          (algebraMap s.L (𝔸f s.L) (b : s.L)) →
        ∀ i : P.I, P.IntegralOpen (s.terminal l) (ι.toRingHom.comp σ) i →
          AnalyticCell (fun w => P.point (P.argument (forgetUnit s.L) w))
            (fun w => ((P.value 0 i)⁻¹ * P.value (P.argument (forgetUnit s.L) w) i)
                ^ ((l.N * m)^2))
            (ofHom (integralAt (s.terminal l) (ι.toRingHom.comp σ)))
            ((stdSpace s.L Unit).jetSeriesPi (fun i => Φ i (star (b : s.L)) * s.direction M B g σ i)
              (primitive s.L (P.coefficient σ) z))

set_option maxHeartbeats 1200000 in
theorem pullback_of_cells (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (ht : P.TerminalCells l) :
    s.TerminalPullback l M B g σ (P.coefficient σ) := by
  intro ι
  let : PadicPlace l.N := ⟨complexToCp ι⟩
  intro δ m hm b hn z hz
  obtain ⟨i,hi⟩ := P.integral_open (s.terminal l) (ι.toRingHom.comp σ)
  exact P.smoothSection_of_germ (s.terminal l) ι (forgetUnit s.L) hj hi ((l.N * m)^2)
    (ht ι δ m hm hn z hz i hi)

end Colmez.ChosenBottom.Stage.PrincipalFrames
