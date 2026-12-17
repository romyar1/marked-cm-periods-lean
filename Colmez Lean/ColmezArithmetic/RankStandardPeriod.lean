import ColmezArithmetic.RankPointwiseStage
import ColmezArithmetic.RankPointFrame
import ColmezArithmetic.RankSourceCoords
import ColmezArithmetic.RankSeedRelabel

/-!
# The two standard Poincaré identities imply the marked column comparison

The inputs are the expansion of the normalized Poincaré map in
Bessel coordinates and its weak period identity there. The output
uses the source, grading, test point, rational kernel and principal
level of the original lower row. The inverse scalar on the compact
part compensates for the scalar on the graded lattice.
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

def standardFrame (hp : s.InitialPoint hx l hc η Y F) :
    Frame D₀ (s.fillingSpace hx l Y F) (Equiv.refl _) :=
  letI := s.fillingFrame hx l Y F
  (s.fillingData_positioned hx l hc h Y F η B hp).frame

set_option maxHeartbeats 1400000 in
structure StandardPeriod where
  t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ
  g : GInf s.L (s.initialSign Y)
  P : Coordinates D₀ →ₗ[ℂ] s.fillingPrincipal hx l Y F D₀
  d : ℂ
  nonzero : d ≠ 0
  expansion : ∀ (p : (D₀).Classes × (D₀).BesselCoord) (z : G s.L (s.fillingSign hx l Y F)),
    (P (.single p 1)).val z =
      d * ∑' γ : (s.fillingSpace hx l Y F).Γ,
        (s.standardFrame hx l hc h Y F η B hp).standardSeed p (γ.val * (show G s.L (s.initialSign Y ∘ (s.initialIndex hx l Y F).symm.symm) from z))
  pair : ∀ (ψ : s.Source hx l hc) (w : s.fillingPrincipal hx l Y F D₀),
    ⟪w, P (T₀ ψ)⟫_ℂ =
      let F' := s.fillingGrading hx l Y F D₀ rfl
      ∫ r : F'.besselGroup, F'.sourceFn t₀ (algFormRep (s.diagram hx).input
        ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η⁻¹) ψ.val) r *
          star (w.val (r.val * ((D₁).arch g,1))) ∂F'.besselMeasure

namespace StandardPeriod
variable {s hx l hc h Y F η B hB hp} (q : s.StandardPeriod hx l hc h Y F η B hB hp)

def multiplier := (s.pointFactor hx l Y F D₀ rfl : ℂ) * q.d

theorem multiplier_ne_zero : q.multiplier ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (s.pointFactor_pos hx l Y F D₀ rfl).ne') q.nonzero

set_option maxHeartbeats 1800000 in
theorem column :
    s.ColumnExpansion hx l hc Y η⁻¹ F q.t₀ q.g D₀
      (s.initialResidue hx l hc Y F D₀ rfl (s.fillingData_mem hx l hc h B)).toMonoidHom
      T₀ ((s.pointFrame hx l hc h Y F η B hp).chart
        (s.filling_ideal hx l hc D₀ rfl (s.fillingData_mem hx l hc h B))) q.multiplier := by
  intro p z
  let ψ := (T₀).symm (.single p 1)
  have he := s.pointwise_stage hx l hc Y h.toArchSize F D₀ rfl rfl
    (s.fillingData_mem hx l hc h B) q.t₀ q.g
    (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η⁻¹) ψ.val)
    (q.P (T₀ ψ)) (q.pair ψ) z
  rw [show T₀ ψ = .single p 1 from (T₀).apply_symm_apply _, q.expansion, ← mul_assoc] at he
  refine he.trans (congrArg (q.multiplier * ·) ?_)
  exact (original_sum ((s.triangle Y).space 0 0) (s.initialIndex hx l Y F).symm
    (s.standardFrame hx l hc h Y F η B hp)
    (s.filling_ideal hx l hc D₀ rfl (s.fillingData_mem hx l hc h B)) p z).symm

end StandardPeriod
end Colmez.ChosenBottom.Stage
