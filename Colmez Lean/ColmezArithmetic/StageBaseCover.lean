import ColmezArithmetic.StageBasePrincipal
import ColmezArithmetic.StageBaseHeight
import ColmezArithmetic.StageFrameCover

/-!
# Every rigid principal model covers the finite Galois coefficient fields

The coefficient field of the enlarged model is the requested field F
itself. The same index trivializes the new line along the entire zero
section.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart}
    {σ : B.L →+* ℂ} (P : s.PrincipalFrames M B g σ h)

set_option maxHeartbeats 1800000 in
theorem frameCover (hp : P.RigidOpen) (hd : P.Control) : s.FrameCover M B g σ (P.coefficient σ) := by
  intro F hF hg _ hb
  let κ := s.intoCover M B σ F hb
  refine ⟨B.extend κ,hg,B.extend_eigen κ h,B.extendFock κ g,F.val.toRingHom,
    AlgHom.id ℚ F,P.extend κ F.val.toRingHom,P.extend_control κ F.val.toRingHom hd,
    P.extend_rigid κ F.val.toRingHom hp,
    fun _ => rfl,s.direction_cover M B g σ F hb,P.extend_coefficient κ F.val.toRingHom,?_⟩
  intro A₀ hA i k hi
  rw [B.extend_part κ g i]
  exact hA hi

end Colmez.ChosenBottom.Stage.PrincipalFrames
