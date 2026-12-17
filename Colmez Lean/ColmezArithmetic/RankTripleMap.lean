import ColmezArithmetic.SeesawTriple
import ColmezArithmetic.RankRowFixed

/-!
# Joined finite maps for the marked row

Only the two finite Weil characters of a consecutive pair occur.
The terminal group acts trivially at the end of the lower row.
-/
noncomputable section
open New New.Exchange New.Seesaw New.Space Matrix New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

abbrev lowerJoint (j : ℕ) := (G.analytic.space (2*j+1)).hom
  (flipSum (G.analytic.space (2*j)) (G.analytic.space (2*j+2)))

abbrev upperJoint (s : a.Stage x) [WeilData s.L] (j : ℕ) := (stdSpace s.L (Rows x (2*j+1))).hom
  (flipSum (stdSpace s.L (Rows x (2*j))) (stdSpace s.L (Rows x (2*j+2))))

abbrev JointMap := ∀ j, 𝒮 (G.lowerJoint j) →ₗ[ℂ] 𝒮 (upperJoint s j)

def inclAt (i : ℕ) (p : Gf s.L (Rows x i)) : Gf s.L (G.analytic.Y i) :=
  if hi : i ≤ G.analytic.len then
    (G.analytic.grading i hi).inclXFin (Relabel.finitePart (s.rowCompact hx i).symm p)
  else 1

theorem inclAt_one (i : ℕ) : G.inclAt i 1 = 1 := by
  unfold inclAt
  split
  · rename_i hi
    rw [map_one]
    exact map_one (G.analytic.grading i hi).inclXFin
  · rfl

theorem inclAt_unit (i : ℕ) (hi : i ≤ G.analytic.len) (ν : unitary (𝔸f s.L)) :
    G.inclAt i (scalarFin (Rows x i) ν) =
      (G.analytic.grading i hi).inclXFin (scalarFin (G.analytic.X i ⊕ Unit) ν) := by
  rw [inclAt,dite_eq_left hi]
  refine congrArg _ (Subtype.ext (Units.ext (Matrix.ext fun j k ↦ ?_)))
  let e := s.rowCompact hx i
  change (Matrix.scalar (Rows x i) ν.val) (e j) (e k) =
    (Matrix.scalar (RowWidth x i ⊕ Unit) ν.val) j k
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]

variable (F : G.JointMap)

def splitEvaluation : G.Evaluation := fun j ↦ splitMap (F j)

def PreservesFinite : Prop :=
  ∀ j < m x/2, ∀ f ∈ (G.lowerJoint j).finitePart, F j f ∈ (upperJoint s j).finitePart

local notation "χ" => pointChar (s := s) (hx := hx) (l := l) (hc := hc)

def Intertwines : Prop :=
  ∀ j < m x/2, ∀ (p : Gf s.L (Rows x (2*j))) (q : Gf s.L (Rows x (2*j+1)))
    (r : Gf s.L (Rows x (2*j+2))), (2*j+2 = m x → r = 1) →
    TripleIntertwines (F j) (χ (2*j)) (χ (2*j+1))
      (G.inclAt (2*j) p) (G.inclAt (2*j+1) q) (G.inclAt (2*j+2) r) p q r

variable (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)

theorem upperEdge_action (i : ℕ) (hi : i < m x) (p : Gf s.L (Rows x i))
    (q : Gf s.L (Rows x (i+1))) :
    (s.upperEdge hx l hc M B g σ₀ i).ω (p,q) =
      liftWeilFin (V := stdSpace s.L (Rows x i)) (V' := stdSpace s.L (Rows x (i+1))) (χ i) (p,q) := by
  rw [upperEdge,upperKernels,dite_eq_left hi]
  rfl

set_option maxHeartbeats 1400000 in
theorem intertwined (hF : G.PreservesFinite F) (he : G.Intertwines F)
    (j : ℕ) (hj : j < m x/2) (p : Gf s.L (Rows x (2*j))) (q : Gf s.L (Rows x (2*j+1)))
    (r : Gf s.L (Rows x (2*j+2))) (hr : 2*j+2 = m x → r = 1)
    (Φ : G.LowerData (2*j)) (Ψ : G.LowerData (2*j+1)) :
    G.splitEvaluation F j (arrowProduct
      (liftWeilFin (χ (2*j)) (G.inclAt (2*j) p,G.inclAt (2*j+1) q) Φ).val
      (liftWeilFin (χ (2*j+1)) (G.inclAt (2*j+1) q,G.inclAt (2*j+2) r) Ψ).val) =
      TensorProduct.map ((s.upperEdge hx l hc M B g σ₀ (2*j)).ω (p,q))
        ((s.upperEdge hx l hc M B g σ₀ (2*j+1)).ω (q,r))
        (G.splitEvaluation F j (arrowProduct Φ.val Ψ.val)) := by
  rw [upperEdge_action M B g σ₀ (2*j) (by omega),upperEdge_action M B g σ₀ (2*j+1) (by omega)]
  exact splitMap_equivariant (F j) _ _ _ _ _ _ _ _ (hF j hj) (he j hj p q r hr) Φ Ψ

end Colmez.ChosenBottom.Stage.GradedRow
