import ColmezArithmetic.ConjFamily
import ColmezArithmetic.ConjMeasured
import ColmezArithmetic.SeparationVacuumStage

/-!
# The actual signed conjugate chart of the marked stage
-/

noncomputable section
namespace Colmez.ChosenBottom.Stage

open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open Vacuum Vacuum.Refinement Vacuum.IdealPeriods
open scoped Classical

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x)
    (M : MarkedSplitting ω j τ s.field)
    [W : WeilData s.L] (P : s.WeilPrepared M) (F : P.Family)
    (law : P.fibre.M.picClass.ParallelogramLaw)

local notation "ι₀" => P.T.val.toRingHom
local notation "Y" => ofParallelogram P.A P.fibre.M P.fibre.r P.fibre.rigid law
local notation "B" => F.D.model

local instance familyActA : ModuleObj (𝓞 s.L) P.A := PairedModel.Preparation.actionA P
local instance familyActQ : ModuleObj (𝓞 s.L) P.Q := PairedModel.Preparation.actionQ P

/-- On every noninitial fibre the polarized dual pair yields the stage chart
with the prescribed diagonal magnitudes. -/
theorem family_conjugate
    (native : SignedAxes Y ι₀ s.L (s.firstPoint M B F.D.fock ι₀ F.D.eigen))
    (graph : (ratio P.fibre.M (characteristic s.L)).picClass = 0)
    (σ : P.T →+* ℂ) (hσ : σ ≠ ι₀) :
    s.ConjugateAt M B F.D.fock ι₀ F.D.eigen P.fibre.rigid law (F.aut σ) := by
  have labels (v) (a' : 𝓞 s.L) :
      ι₀ ((P.ψ.comp (typeLabel (ω.comp M.ι) (s.field.induce S) (P.b v))) (a' : s.L)) = Φ v (a' : s.L) :=
    (P.compatible _).trans (AlgHom.congr_fun (P.hb v) (a' : s.L))
  have hi := label_comp_injective (typeLabel_injective (ω.comp M.ι) (s.field.induce S)) P.ψ
  have hη : (F.aut σ).toRingHom.comp ι₀ = σ := RingHom.ext (F.compatible σ)
  have h₀ := s.native_prepared M P F law native
  let : ModuleObj (𝓞 s.L) (Y).group := P.actionA
  let : Finite F.J := F.finiteJ
  obtain ⟨V,y,hy,hn,H⟩ := metric_axes (M := Y) (E := s.L) P.U
    (F.D.first σ) (F.D.second σ) P.b labels s.units_for_tate law graph hη h₀
    F.emb F.pos F.cls (F.conjugate σ hσ) ((F.D.chart.metrics hi F.D.first).datum σ)
    ((F.D.chart.metrics hi F.D.second).datum σ) ((F.D.chart.metrics hi F.D.first).regular σ)
    ((F.D.chart.metrics hi F.D.second).regular σ)
  exact s.measured_to_chart M P F law σ V y hy hn H

end Colmez.ChosenBottom.Stage
