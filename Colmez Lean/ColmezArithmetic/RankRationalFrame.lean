import ColmezArithmetic.SeesawFlipColumn
import ColmezArithmetic.SeesawRationalFrame
import ColmezArithmetic.RankRationalPlane
import ColmezArithmetic.RankOuterFrame

/-!
# From rational splitting coordinates to the marked finite frame

Both frame identities follow from field-valued coordinates. In the
last pair the second coordinate equation has zero right hand side,
and its matrix of coefficients can be chosen zero.
-/
noncomputable section
open New New.Seesaw New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (i : Fin (m x/2))
local notation "a₀" => s.distinguishedRow hx (2*i.val)
local notation "b₀" => s.distinguishedRow hx (2*i.val+2)
local notation "H" => markedUnitary (s.row_split hx l hc) a₀ b₀
local notation "η" => (New.Weil.normNegOne (E := s.L) : 𝔸f s.L)
local notation "c₀" => planeValue (s.row_split hx l hc) a₀ b₀
local notation "Z" => Rows x (2*i.val) ⊕ Rows x (2*i.val+2)

local notation "X" => G.analytic.Y (2*i.val) ⊕ G.analytic.Y (2*i.val+2)
local notation "e" => terminalIdem (s.factorHalf hx l hc)
local notation "u" => s.latticeScale hx l hc (2*i.val)
local notation "v" => s.latticeScale hx l hc (2*i.val+2)
local notation "f" => flipFactor s.L
local notation "φ" => algebraMap s.L (𝔸f s.L)
local notation "d" => s.pairFactor hx l hc i
local notation "r" => e * Units.val (f) * Subtype.val (u)
local notation "V₀" => G.analytic.space (2*i.val)
local notation "V₂" => G.analytic.space (2*i.val+2)

set_option maxHeartbeats 1200000 in
theorem inclusionRaw_finite :
    (flipSum V₀ V₂).xFin⁻¹.val * (G.inclusionRaw i).map φ *
      (flipSum (stdSpace s.L (Rows x (2*i.val))) (stdSpace s.L (Rows x (2*i.val+2)))).xFin.val =
        G.outerEmbedding i := by
  apply flip_embedding
  intro j
  exact flip_column V₀ V₂ (G.sourceRaw i (Pi.single j 1) 0) (G.targetRaw i (Pi.single j 1) 0)
    (d j) (G.outerMap i (Pi.single j 1,0)) (G.sourceRaw_definite i j) (G.targetRaw_definite i j)

set_option maxHeartbeats 1200000 in
theorem isotropicRaw_finite :
    r • ((flipSum V₀ V₂).xFin⁻¹.val * (G.isotropicRaw i).map φ) =
      e • extraColumn (G.outerMap i) := by
  refine Matrix.ext fun k _ ↦ ?_
  exact congrFun (flip_column V₀ V₂ (G.sourceRaw i 0 1) (G.targetRaw i 0 1)
    r (e • G.outerMap i (0,1)) (G.sourceRaw_plane i) (G.targetRaw_plane i)) k

structure RationalSplitting (i : Fin (m x/2)) where
  poles : Type
  [fin : Fintype poles]
  [dec : DecidableEq poles]
  D : (G.lowerJoint i).Splitting (upperJoint s i) poles
  middle : D.i = G.inclusionRaw i ⊗ₖ inclMatrix s.L ((G.middleGrade i).indexEquiv ∘ Sum.inl)
  C : Matrix poles (Unit × Rows x (2*i.val+1)) s.L
  included : D.k * C = G.isotropicRaw i ⊗ₖ inclMatrix s.L ((G.middleGrade i).indexEquiv ∘ Sum.inl)

set_option maxHeartbeats 1500000 in
def finiteSplitting (P : G.RationalSplitting i) : G.OuterSplitting i where
  poles := P.poles
  fin := P.fin
  dec := P.dec
  D := P.D
  middle := by
    let := P.fin
    let := P.dec
    exact (rational_middle (G.middleGrade i) P.D (G.inclusionRaw i) P.middle).trans
      (congrArg (fun T : G.PairLeft i ↦ T ⊗ₖ (G.PairRight i)ᵀ) (G.inclusionRaw_finite i))
  plane := r • P.C.map φ
  included := by
    let := P.fin
    let := P.dec
    rw [Matrix.mul_smul]
    erw [rational_plane (G.middleGrade i) P.D (G.isotropicRaw i) P.C P.included,
      ← smul_kronecker,G.isotropicRaw_finite,smul_kronecker]
    rfl

end Colmez.ChosenBottom.Stage.GradedRow
