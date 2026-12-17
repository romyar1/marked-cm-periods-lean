import ColmezArithmetic.SeparationWeilMarked
import ColmezArithmetic.StageBasePoints
import ColmezArithmetic.StageBaseDirections

/-!
# Extension of the marked division points before choosing a theta basis

The division relation is an equality of points on the extended group.
Its projection is the original equality and both points have the same
structure morphism.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart}
    [Field T] [NumberField T] (κ : B.L →ₐ[ℚ] T) (σ : T →+* ℂ)
    {ρ : ℂ ≃+* ℂ} (Q : s.DivisionMarking M B g (σ.comp κ.toRingHom) h ρ)

local notation "A₁" => B.extend κ
local notation "g₁" => B.extendFock κ g
local notation "h₁" => B.extend_eigen κ h

set_option maxHeartbeats 2000000 in
def DivisionMarking.extend : s.DivisionMarking M A₁ g₁ σ h₁ ρ where
  T := Q.T
  p := Q.p
  norm := Q.norm
  minimal := Q.minimal
  division := by
    let : Algebra B.L T := κ.toAlgebra
    let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
    let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
    let := Q.T.weil s.units_for_tate
    let τ₁ := (ρ : ℂ →+* ℂ).comp σ
    dsimp only
    intro N hN
    have hp : CategoryTheory.IsPullback (B.C.projection T).left (B.C.extend T).A.hom
        B.C.A.hom (intBase B.L T) :=
      (isGroupBaseChange_counit (O := 𝓞 s.L) (A := B.C.A) (intBase B.L T)).isPullback
    apply hp.hom_ext
    · have hx := B.extend_exp_point κ h σ
        (Axis.linear (Equiv.refl _) (s.markedAxes M B) (B.C.regular (σ.comp κ.toRingHom))
          (s.direction_ne M B g (σ.comp κ.toRingHom)) (halfPoint N (divisionGenerator s.L hN)))
      have hy := B.extend_exp_point κ h τ₁
        (Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular ((τ₁).comp κ.toRingHom))
          (s.direction_ne M B g ((τ₁).comp κ.toRingHom))
            (halfPoint N (divisionGenerator (Fibre s.L ρ) hN)))
      exact (hy.trans (Q.division N hN)).trans
        ((congrArg (fun v => specMap (ρ : ℂ →+* ℂ) ≫ v) hx.symm).trans
          (Category.assoc _ _ _).symm)
    · erw [Category.assoc,Over.w,Over.w]
      change complexBase ((ρ : ℂ →+* ℂ).comp σ) =
        specMap (ρ : ℂ →+* ℂ) ≫ complexBase σ
      rw [complexBase,complexBase,specMap,← Spec.map_comp]
      rfl

end Colmez.ChosenBottom.Stage
