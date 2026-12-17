import ColmezArithmetic.SeparationWeilFamily
import ColmezArithmetic.ConjProjective

/-!
# Choosing the projective system and the pair of Hodge charts
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.PairedModel.Preparation
variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (P : Preparation η S)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1800000 in
theorem family (ρ : E →ₐ[ℚ] K) : Nonempty P.Family := by
  obtain ⟨_,_,_,hn,hp,_,hd,he⟩ := P.projectivePower
  exact P.family_of_projectivePower ρ hn hp hd he

end Colmez.PairedModel.Preparation
