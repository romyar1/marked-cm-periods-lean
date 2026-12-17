import ColmezArithmetic.StageBaseModel
import ColmezArithmetic.SeparationAuxTransport

/-!
# The same marked directions over any prescribed field of definition

The inclusion into the complex numbers restricts to the chosen embedding
of the model, using exactly the normal-closure containment in FrameCover.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    {T : Type} [Field T] [NumberField T] (κ : B.L →ₐ[ℚ] T)

theorem extend_index (v : InfinitePlace s.L) :
    s.index M (B.extend κ) v = s.index M B v := by
  refine B.distinct (AlgHom.ext fun y => (ω.comp M.ι).injective ?_)
  exact AlgHom.congr_fun ((s.index_spec M (B.extend κ) v).trans (s.index_spec M B v).symm) y

theorem extend_direction (σ' : T →+* ℂ) :
    s.direction M (B.extend κ) (B.extendFock κ g) σ' =
      s.direction M B g (σ'.comp κ.toRingHom) := by
  funext v
  change g.z (σ'.comp κ.toRingHom) (s.index M (B.extend κ) v) = _
  rw [s.extend_index]
  rfl

variable (σ : B.L →+* ℂ) (F : IntermediateField ℚ ℂ) (hF : galoisClosureC B.L ≤ F)

def intoCover : B.L →ₐ[ℚ] F :=
  (IntermediateField.inclusion hF).comp (toGaloisClosureC B.L σ)

theorem direction_cover [NumberField F] :
    s.direction M (B.extend (s.intoCover M B σ F hF))
      (B.extendFock (s.intoCover M B σ F hF) g) F.val.toRingHom =
      s.direction M B g σ := by
  rw [s.extend_direction]
  rfl

end Colmez.ChosenBottom.Stage
