import New.Spanning.Unfolding.Setup
import ColmezArithmetic.RankGram

/-!
# The full amplitude blocks

The full amplitudes here are the actual Axiom Math sums over
rational matrices with prescribed reduction. The order of the two
vectors follows the convention that the first slot is conjugate
linear.
-/

noncomputable section
open New New.Filling
open scoped Classical InnerProductSpace

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Coordinates (S : Filling E 𝔰) := EuclideanSpace ℂ (S.Classes × S.BesselCoord)

def Blocks (S : Filling E 𝔰) (R : S.ResidueGL → Module.End ℂ H)
    (P : Coordinates S →ₗ[ℂ] H) : Prop :=
  ∀ (s : S.ResidueGL) (x y : S.Classes × S.BesselCoord),
    ⟪R s (P (.single y 1)), P (.single x 1)⟫_ℂ =
      S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume

end Colmez.RankFilling
