import ColmezArithmetic.RankBesselExistence
import ColmezArithmetic.RankStageFrame

/-!
# The initial comparison with the marked Bessel systems

The initial grading fixes the row labels. A real system is constructed
for this grading, with the actual terminal prime, class level and two
auxiliary primes. The comparison asks for coordinates and identities
for the individual columns, independently of admissibility.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x)
    [WeilData s.L] (u : s.ScalarAction hx l hc) (ha : ArchSize a.Q x)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

local notation "D₀" => s.fillingData hx l hc h B

set_option maxHeartbeats 1800000 in
structure InitialComparison where
  compact : (Y (m x)).IsStd
  η : unitary (𝔸f s.L)
  t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ
  g : GInf s.L (s.initialSign Y)
  frame : RankFilling.Frame D₀ ((s.triangle Y).space 0 0) (s.initialIndex hx l Y F)
  coords : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀
  d : ℂ
  nonzero : d ≠ 0
  column : s.ColumnExpansion hx l hc Y η F t₀ g D₀
    (s.initialResidue hx l hc Y F D₀ rfl (s.fillingData_mem hx l hc h B)).toMonoidHom coords
    (frame.chart (s.filling_ideal hx l hc D₀ rfl (s.fillingData_mem hx l hc h B))) d
  z : ℂ
  comparison : ∀ φ ∈ s.traceSource hx l hc u,
    s.endpoint hx Y ha compact ((s.triangle Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
      (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • C φ

set_option maxHeartbeats 800000 in
def InitialData : Prop :=
  ∃ (Y : s.Lower) (F : s.InitialGrading l Y),
    ∀ B, s.RealType hx l Y F B → Nonempty (s.InitialComparison hx l hc h u ha C Y F B)

end Colmez.ChosenBottom.Stage
