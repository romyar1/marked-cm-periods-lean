import ColmezArithmetic.RankPoincareFit
import ColmezArithmetic.RankPoincarePeriod
import ColmezArithmetic.RankPairIdentities

/-!
# The initial period formula at the actual marked filling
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

set_option maxHeartbeats 2200000 in
theorem standard_period (hg : F.genericConst = s.initialConstant l)
    (had : (D₀).IsAdmissible) :
    Nonempty (s.StandardPeriod hx l hc h Y F η B hB hp) := by
  let := s.fillingFrame hx l Y F
  let := had
  let H := s.poincare_fit hx l hc h Y F η B hB hp
  obtain ⟨g,t,P,d,hd,hP,ht⟩ := normalized_columns H (s.fillingData_generic hx l hc Y F h B hg)
  refine ⟨⟨t,(D₁).arch.symm g,P,d,hd,?_,?_⟩⟩
  · intro p z
    exact hP p z
  · intro ψ w
    rw [(D₁).arch.apply_symm_apply]
    rw [map_inv (scalarFin (Rows x 0)) η]
    exact ht ψ w

theorem initial_period_formula : s.InitialPeriodFormula hx l hc h := by
  intro B₀ h₀ had
  let G := s.chosenRow hx l hc
  exact s.standard_period hx l hc h G.Y G.initial (s.latticeScale hx l hc 0)
    B₀ h₀ G.initialPoint G.constant had

end Colmez.ChosenBottom.Stage
