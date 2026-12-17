import ColmezArithmetic.ConjUniform
import ColmezArithmetic.SeparationWeilFamily
import ColmezArithmetic.TateLocalChart

/-!
# Reading the two measured exponentials on the prepared stage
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

local instance familyField : Field F.D.model.L := F.D.model.fieldL
local instance familyNumber : NumberField F.D.model.L := F.D.model.numberL

theorem native_prepared
    (native : SignedAxes Y ι₀ s.L (s.firstPoint M B F.D.fock ι₀ F.D.eigen)) :
    SignedAxes Y ι₀ s.L (markedExpMap (M := Y)
      (P.U.uniform.ofLinearEquiv (CMExponential.placeCoordinates P.b))) := by
  have he : s.firstPoint M B F.D.fock ι₀ F.D.eigen = markedExpMap (M := Y)
      (P.U.uniform.ofLinearEquiv (CMExponential.placeCoordinates P.b)) := by
    apply AddMonoidHom.ext
    intro z
    refine (s.paired_firstPoint M F.D (F.first.trans F.second.symm) P.b P.hb z).trans ?_
    refine (DFunLike.congr_fun F.first _).trans ?_
    let : ModuleObj (𝓞 s.L) (Y).group := P.actionA
    exact (marked_uniform (M := Y) P.U _).symm
  rw [← he]
  exact native

theorem family_direction (σ : P.T →+* ℂ) (i : InfinitePlace s.L) :
    ‖s.direction M B F.D.fock σ i‖ ^ 2 =
      ‖F.D.model.C.t σ (P.b i)‖ * ‖F.D.model.D.t σ (P.b i)‖ := by
  have ha := s.markedAxes_unique M B P.b P.hb
  have h := F.D.fock.pairing σ (P.b i)
  have hv : (((F.D.fock.unit (P.b i) : (𝓞 F.D.model.L)ˣ) : 𝓞 F.D.model.L) :
      F.D.model.L) = 1 := rfl
  erw [hv,map_one,norm_one,mul_one] at h
  change ‖F.D.fock.z σ (s.markedAxes M B i)‖ ^ 2 = _
  erw [ha]
  exact h

theorem measured_to_chart
    (σ : P.T →+* ℂ) (T : WeilData (Fibre s.L (F.aut σ)))
    (y : InfinitePlace s.L → ℂ) (hy : ∀ i, y i ≠ 0)
    (hn : ∀ i, ‖y i‖ ^ 2 = ‖F.D.model.C.t σ (P.b i)‖ * ‖F.D.model.D.t σ (P.b i)‖)
    (H : letI := T
         SignedAxes Y σ (Fibre s.L (F.aut σ))
           ((F.D.first σ).u.comp (Axis.linear (places s.L (F.aut σ)).symm P.b
             (F.D.model.C.regular σ) hy).toLinearEquiv.toAddMonoidHom)) :
    s.ConjugateAt M B F.D.fock ι₀ F.D.eigen P.fibre.rigid law (F.aut σ) := by
  let ρ := F.aut σ
  have hη : (F.aut σ).toRingHom.comp ι₀ = σ := RingHom.ext (F.compatible σ)
  have ha := s.markedAxes_unique M B P.b P.hb
  unfold ConjugateAt
  dsimp only
  erw [hη]
  refine ⟨y,T.j,?_,hy,T,rfl,?_⟩
  · intro i
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hn i).trans (s.family_direction M P F σ i).symm)
  · let := T
    let := F.D.model.isogeny.action
    change SignedAxes Y σ (Fibre s.L ρ) ((F.D.model.exponential F.D.eigen σ).u.comp
      (Axis.linear (places s.L ρ).symm (s.markedAxes M B)
        (F.D.model.C.regular σ) hy).toLinearEquiv.toAddMonoidHom)
    erw [F.D.exponential σ,ha]
    exact H

end Colmez.ChosenBottom.Stage
