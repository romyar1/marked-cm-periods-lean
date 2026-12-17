import ColmezArithmetic.RankGeometricTensor
import ColmezArithmetic.SeesawTripleFrame

/-!
# Applying the frame criterion to all pairs of the marked row

The final component is prescribed to be trivial only when the pair
reaches the terminal index. The lower action at that position is
already the identity by definition of the row.
-/
noncomputable section
open New New.Exchange New.Seesaw New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (P : ∀ i : Fin (m x/2), G.PairGeometry i)

local notation "χ" => pointChar (s := s) (hx := hx) (l := l) (hc := hc)

def FrameCompatible : Prop :=
  ∀ i : Fin (m x/2), ∀ (p : Gf s.L (Rows x (2*i.val))) (q : Gf s.L (Rows x (2*i.val+1)))
    (r : Gf s.L (Rows x (2*i.val+2))), (2*i.val+2 = m x → r = 1) →
    letI := (P i).fin
    letI := (P i).dec
    TripleFrame (P i).D (P i).shift (χ (2*i.val)) (χ (2*i.val+1))
      (G.inclAt (2*i.val) p) (G.inclAt (2*i.val+1) q) (G.inclAt (2*i.val+2) r) p q r

set_option maxHeartbeats 1300000 in
theorem finiteMap_intertwines (h : G.FrameCompatible P) : G.Intertwines (G.finiteMap P) := by
  intro j hj p q r hr
  let i : Fin (m x/2) := ⟨j,hj⟩
  let := (P i).fin
  let := (P i).dec
  rw [finiteMap,dite_eq_left hj]
  exact intertwines_of_frame (P i).D (P i).shift _ _ _ _ _ p q r (h i p q r hr)

end Colmez.ChosenBottom.Stage.GradedRow
