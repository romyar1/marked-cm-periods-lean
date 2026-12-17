import ColmezArithmetic.StageLocalOutput
import ColmezArithmetic.StageRigidOpen
import ColmezArithmetic.StageIntegralRead

/-!
# Extending a rigidified model to the field of the outputs

The comparison of directions and of the section scalar is made once
on the complex fiber, before choosing any local embedding. The only
field extensions used here are finite Galois fields containing the two
normal closures.
-/
noncomputable section
open New New.Space New.Gf NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ : B.L →+* ℂ) (z : ℂ)


set_option maxHeartbeats 800000 in
def FrameCover : Prop :=
  ∀ F : IntermediateField ℚ ℂ, NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      ∃ (B' : CMModel (ω.comp M.ι) (s.field.induce S)) (_ : IsGalois ℚ B'.L)
          (e : B'.Eigenchart) (g' : B'.Fock) (σ' : B'.L →+* ℂ) (ι : F →ₐ[ℚ] B'.L)
          (P : s.PrincipalFrames M B' g' σ' e),
        P.Control ∧ P.RigidOpen ∧ (∀ x, σ' (ι x) = x) ∧ s.direction M B' g' σ' = s.direction M B g σ ∧
          P.coefficient σ' = z ∧
          ∀ A₀ : CMModel (ω.comp j) S, M.Transfers B A₀ → M.Transfers B' A₀

set_option maxHeartbeats 850000 in
def JetCover : Prop :=
  ∀ F : IntermediateField ℚ ℂ, NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      ∃ w : s.FramedChart M B g σ z F,
        ∀ p : Nat.Primes, ∀ η : ℂ ≃+* PadicAlgCl p.val,
          s.CommonJets hx l hc p η (s.direction M B g σ) z M w.model w.σ

end Colmez.ChosenBottom.Stage
