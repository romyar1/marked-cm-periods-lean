import New.Spanning.Unfolding.PoincareSeries
import ColmezArithmetic.RankStandardPeriod

/-!
# The standard Bessel coordinates fit the marked filling

The inverse compact scalar is the central element in the fit.
The finite point, reduction at the chosen places, real type,
and idempotence have all been constructed at the marked stage.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (η : unitary (𝔸f s.L))
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hB : s.RealType hx l Y F B) (hp : s.InitialPoint hx l hc η Y F)

local notation "D₀" => s.fillingData hx l hc h B
local notation "D₁" => s.fillingTests hx l hc Y F D₀ rfl (s.fillingData_mem hx l hc h B)
local notation "T₀" => s.fillingCoords hx l hc h Y F B hB

private theorem cancelBasis {A B C : Type} (d : A ≃ B) (f : A ≃ C) :
    d.trans (f.symm.trans d).symm = f := by
  ext i
  simp

include hp hB in
set_option maxHeartbeats 1400000 in
theorem poincare_fit :
    letI := s.fillingFrame hx l Y F
    (D₀).Fits (s.fillingSpace hx l Y F) (s.fillingParam hx l Y F)
      (s.diagram hx).input (s.fillingGrading hx l Y F D₀ rfl)
      (scalarFin (s.initialShape hx).κ η)⁻¹ := by
  let := s.fillingFrame hx l Y F
  refine ⟨hB,?_,s.filling_idempotent hx l Y h.toArchSize F,
    s.fillingData_point hx l hc h Y F η B hp,fun g ↦ (New.Seesaw.commute_scalarFin g).inv_left⟩
  change s.fillingIndex hx l Y F = (s.initialShape hx).besselIndexEquiv
  rw [fillingIndex,initialIndex]
  erw [cancelBasis]
  rfl

set_option maxHeartbeats 1600000 in
theorem poincare_coordinates :
    letI := s.fillingFrame hx l Y F
    (s.poincare_fit hx l hc h Y F η B hB hp).sourceFormCoords = T₀ := by
  let := s.fillingFrame hx l Y F
  rfl

set_option maxHeartbeats 1600000 in
theorem poincare_seed (p : (D₀).Classes × (D₀).BesselCoord)
    (z : G s.L (s.fillingSign hx l Y F)) :
    letI := s.fillingFrame hx l Y F
    (s.poincare_fit hx l hc h Y F η B hB hp).cutBessel p z =
      (s.standardFrame hx l hc h Y F η B hp).standardSeed p z := by
  let := s.fillingFrame hx l Y F
  rfl

end Colmez.ChosenBottom.Stage
