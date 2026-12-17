import ColmezArithmetic.RankStringFrame
import ColmezArithmetic.RankStringAction
import ColmezArithmetic.SeesawTripleMatrices
import ColmezArithmetic.RankTripleFrame

/-!
# Reducing finite equivariance to the matrix calculation

After fixing the three gradings, the zero-term action only needs the
middle block and the action on the isotropic frame with its determinant.
The rank twists and the translation are both taken care of here.
-/
noncomputable section
open New New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (F : ∀ i : Fin (m x/2), G.StringFrame i)

def MatricesCompatible : Prop :=
  ∀ i : Fin (m x/2), ∀ (p : Gf s.L (Rows x (2*i.val))) (q : Gf s.L (Rows x (2*i.val+1)))
    (r : Gf s.L (Rows x (2*i.val+2))), (2*i.val+2 = m x → r = 1) →
    letI := (F i).fin
    letI := (F i).dec
    TripleMatrices (F i).D (G.inclAt (2*i.val) p) (G.inclAt (2*i.val+1) q)
      (G.inclAt (2*i.val+2) r) p q r

variable [Fact l.N.Prime]

abbrev stringFrames (i : Fin (m x/2)) : G.PairGeometry i := G.stringGeometry i (F i)

set_option maxHeartbeats 1400000 in
theorem frame_compatible (hm : G.MatricesCompatible F) : G.FrameCompatible (G.stringFrames F) := by
  intro i p q r hr
  let := (F i).fin
  let := (F i).dec
  have h := hm i p q r hr
  exact matrix_action (F i).D (G.pairShift i) _ _ _ _ _ p q r
    (G.inclAt_det _ p (by omega)) (G.inclAt_det _ q (by omega))
    (G.inclAt_det _ r fun _ ↦ hr (by omega)) (G.pairShift_fixed i p q r hr) h

theorem string_intertwines (hm : G.MatricesCompatible F) :
    G.Intertwines (G.finiteMap (G.stringFrames F)) :=
  G.finiteMap_intertwines (G.stringFrames F) (G.frame_compatible F hm)

end Colmez.ChosenBottom.Stage.GradedRow
