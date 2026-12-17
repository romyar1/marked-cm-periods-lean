import ColmezArithmetic.StageBaseTransport
import ColmezArithmetic.StageBaseHeight
import ColmezArithmetic.StageRigidOpen

/-!
# The principal model over the larger coefficient field

Norms of the transported frames depend only on their embedding.
Restriction therefore computes the same normalized archimedean mean.
-/
noncomputable section
open New New.Arakelov New.Space NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart}
    [Field T] [NumberField T] (κ : B.L →ₐ[ℚ] T) (σ : T →+* ℂ)
    (P : s.PrincipalFrames M B g (σ.comp κ.toRingHom) h)

local notation "A₁" => B.extend κ
local notation "g₁" => B.extendFock κ g
local notation "h₁" => B.extend_eigen κ h

set_option maxHeartbeats 1200000 in
theorem normLog_over (τ' : T →+* ℂ) :
    (P.transportOver κ σ (liftEmbedding σ τ')).normLog =
      P.basisNorm (τ'.comp κ.toRingHom) := by
  refine ((P.transportOver κ σ (liftEmbedding σ τ')).normLog_eq rfl).trans
    (Eq.trans ?_ (P.basisNorm_eq _).symm)
  have he : (liftEmbedding σ τ' : ℂ →+* ℂ).comp (σ.comp κ.toRingHom) =
      τ'.comp κ.toRingHom := by
    rw [← RingHom.comp_assoc,lift_comp]
  exact congrArg Real.log ((congrArg (fun v : ℂ => ‖v‖) (P.transportOver_value κ σ (liftEmbedding σ τ'))).trans
    ((P.coefficient_at (liftEmbedding σ τ')).trans (congrArg (fun t => ‖P.coefficient t‖) he)))

set_option maxHeartbeats 1200000 in
theorem degree_over (hd : P.Degree) :
    -Arch.mean (fun τ' => (P.transportOver κ σ (liftEmbedding σ τ')).normLog) =
      -((A₁).C.height / 2 + (A₁).n / 4 * Real.log (2 * Real.pi)) := by
  rw [show (fun τ' => (P.transportOver κ σ (liftEmbedding σ τ')).normLog) =
         (fun τ' => P.basisNorm (τ'.comp κ.toRingHom)) from funext (P.normLog_over κ σ),
    Arch.mean_extend,B.extend_height κ g]
  exact hd

set_option maxHeartbeats 1800000 in
def extend : s.PrincipalFrames M A₁ g₁ σ h₁ where
  marked := P.marked
  I := P.I
  line := P.lineOver κ σ
  basis := P.basisOver κ σ
  polarized := P.polarizedOver κ σ
  k := P.k
  R := P.originOver κ σ
  transport := P.transportOver κ σ

theorem extend_degree (hd : P.Degree) : (P.extend κ σ).Degree := P.degree_over κ σ hd

set_option maxHeartbeats 1300000 in
theorem extend_control (hd : P.Control) : (P.extend κ σ).Control := by
  change MeanControl x (A₁).n (Arch.mean (fun τ' => (P.transportOver κ σ (liftEmbedding σ τ')).normLog))
    (A₁).C.height
  rw [show (fun τ' => (P.transportOver κ σ (liftEmbedding σ τ')).normLog) =
      (fun τ' => P.basisNorm (τ'.comp κ.toRingHom)) from funext (P.normLog_over κ σ),
    Arch.mean_extend,B.extend_height κ g]
  exact hd

theorem extend_coefficient :
    (P.extend κ σ).coefficient σ = P.coefficient (σ.comp κ.toRingHom) :=
  (P.extend κ σ).origin.trans ((P.originOver_value κ σ).trans P.origin.symm)

set_option maxHeartbeats 1200000 in
attribute [local instance 2000] New.instModuleObjInt in
theorem extend_rigid (hp : P.RigidOpen) : (P.extend κ σ).RigidOpen := by
  let : Algebra B.L T := κ.toAlgebra
  let q : Over.mk (intBase B.L T) ⟶ Over.mk (𝟙 (Spec (of (𝓞 B.L)))) :=
    Over.homMk (intBase B.L T) (Category.comp_id _)
  have hz : LandsIn (0 : Over.mk (intBase B.L T) ⟶ B.C.A).left (P.line.opens P.k) := by
    rw [← comp_zero q]
    exact LandsIn.comp hp q.left
  have he := (B.C.cartesian T).push_zero (Category.id_comp (intBase B.L T))
  rw [← he] at hz
  exact landsIn_preimage.mpr hz

end Colmez.ChosenBottom.Stage.PrincipalFrames
