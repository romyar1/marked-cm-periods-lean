import ColmezArithmetic.GoodReadingPrincipalFrame
import ColmezArithmetic.GoodReadingData

/-!
# The principal frame input for a chain of varying weights
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h)

open Local.FrameReading HodgeChart MvPowerSeries
attribute [local instance] Colmez.ChosenBottom.Stage.rayPrime
variable [IsGalois ℚ K] (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

open Local.Ordinary Local.Good Scales

variable (l : s.Levels) (D₀ : Budget a)

/-- A single chain of integral linear combinations of Schur jets. The same
complex comparison, chart at the integral origin and local theta frame
serve all its edges. The cube, adjunction and trace graph are consequences
of the principal frames and do not enter this predicate. -/
def Matrices (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    ∃ (ξ : ℂ ≃+* ℂ_[p.val]) (i : P.I) (F : MvPowerSeries d.I ℂ),
      complexPlace p ι ξ = σ₀ ∧ P.IntegralOpen p ι i ∧
      Taylor F (fun v => P.value (P.argument e v) i) ∧
      ∀ r j, ReadsMatrix ξ (s.modelParameters M B p ι e) (B.C.integralOrigin p ι).affine.universal
        (normalized F) ((d.L r).F j)

end Colmez.ChosenBottom.Stage.PrincipalFrames
