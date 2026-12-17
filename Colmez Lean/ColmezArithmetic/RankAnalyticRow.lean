import ColmezArithmetic.RankLower
import ColmezArithmetic.SeesawComparison
import ColmezArithmetic.SeesawResidues
import Lib.Adelic.AutomorphicForms.Cuspidality
import Lib.Weil.Seesaw

/-!
# The same lower row in the rank and seesaw arguments

Given only the geometric gradings on the row, supply its characters,
finite point indicators and real harmonics by the triangle. The arrow
laws, principal invariance, residue description and identification of
the two ways to normalize the chain follow from the construction.
-/

noncomputable section

open New New.Space New.Exchange New.Grading New.Fock NumberField Fintype
open Colmez.Seesaw

namespace Colmez.RankChain.Triangle

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (D : Triangle E B T) {𝔪 : Modulus E} {m : ℕ}

/-- Only geometric choices. The last outgoing grading, used once in
the terminal evaluation, is left separate as in the analytic row. -/
structure Filling (m : ℕ) where
  N : E
  X : ℕ → Type
  [fintypeX : ∀ i, Fintype (X i)]
  [decEqX : ∀ i, DecidableEq (X i)]
  grading : ∀ i, i ≤ m → Grading (D.space 0 i) N (X i ⊕ Unit) (m-i)
  constant : ∀ i (hi : i+1 ≤ m),
    (grading (i+1) hi).genericConst = (grading i (Nat.le_of_succ_le hi)).genericConst

attribute [instance] Filling.fintypeX Filling.decEqX

variable (F : D.Filling m) (z : Auxiliary 𝔪 (m+1)) (o H : ℕ)

/-- Schwartz datum associated to the actual forward operator. -/
def datum (𝔪 : Modulus E) (i : ℕ) : 𝒮 ((D.space 0 i).hom (D.space 0 (i+1))) :=
  modDatum (D.space 0 i) (D.space 0 (i+1)) 𝔪 (pointDatum 𝔪.ResidueRing)
    (polyVector (realSigns E (homSigns _ _)) (D.polyUp o H 0 i))

def analyticRow : AnalyticRow E where
  len := m
  N := F.N
  Y := Column B T
  X := F.X
  signs := rowSign T D.label 0
  space := D.space 0
  grading := F.grading
  char i := plusChar z o H (0+i+1)
  datum := D.datum o H 𝔪
  genericConst_eq := F.constant
  source := 0

abbrev J (B T : Type) [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (𝔪 : Modulus E) (i : ℕ) : Subgroup (Gf E (Column B T i)) := 𝔪.levelOfSubgroup ⊥

abbrev kernel (i : ℕ) := D.kernels 0 i false

/-- The actual Schwartz data of the row meet the residue hypothesis
in the proof of the Heisenberg frequency bound. -/
theorem residues : (D.analyticRow F z o H).ResidueData 𝔪 := by
  intro i _
  exact ⟨polyVector (realSigns E (homSigns _ _)) (D.polyUp o H 0 i),
    pointDatum 𝔪.ResidueRing, rfl⟩

/-- The forward chain used in the seesaw is exactly the weighted
chain used in the injection theorem. -/
theorem forward_forms (x : D.Forms 0 0) (l : ℕ) :
    let R := D.analyticRow F z o H
    forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J B T 𝔪 i)) D.kernel x l =
      weighted (D.up z o H) (index B T 𝔪) 0 l x := by
  intro R
  induction l with
  | zero => rfl
  | succ l ih =>
    change (stdLevelIndex (J B T 𝔪 l) : ℂ) • D.up z o H 0 l
        (forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J B T 𝔪 i)) D.kernel x l) =
      index B T 𝔪 l • D.up z o H 0 l (weighted (D.up z o H) (index B T 𝔪) 0 l x)
    rw [ih, principal_index]

/-- Every arrow has principal invariance, in particular the first one
at which the test is required to have principal level. -/
theorem datum_invariant (i : ℕ) :
    let R := D.analyticRow F z o H
    ∀ g ∈ J B T 𝔪 i, twistedPairWeil (R.char i) ((1, g), 1) (R.datum i) = R.datum i := by
  intro R g hg
  exact principal_datum_fixed (D.space 0 i) (D.space 0 (i+1)) 𝔪
    (a := plusChar z o H (0+i+1)) (z.left_weight o H _ _) (z.left_weight o H _ _)
    (z.off_pow _) (z.off_pow _) (pointDatum 𝔪.ResidueRing)
    (polyVector (realSigns E (homSigns _ _)) (D.polyUp o H 0 i)) hg (one_mem _)

variable [Nonempty B] (h : D.Matches o H (m+1))
include h

/-- The ordinary and conjugate test arrows required by the seesaw. -/
theorem arrows :
    let R := D.analyticRow F z o H
    (∀ i < R.len+1, IsArrow (rowKernel R.space R.char i) (D.kernel i) (D.kernel (i+1))
      (R.datum i)) ∧
    (∀ i < R.len+1, IsArrow (rowKernel R.space R.char i).swap
      (star (D.kernel (i+1))) (star (D.kernel i)) (R.datum i)) := by
  intro R
  constructor
  · intro i hi
    exact (D.edge_up z o H h 0 i (by rw [zero_add]; exact hi)).isArrow_lift
      (D.space 0 i) (D.space 0 (i+1)) (pointDatum 𝔪.ResidueRing) ()
  · intro i hi
    exact (D.edge_up z o H h 0 i (by rw [zero_add]; exact hi)).isPairEdge.isArrow_swap_star
      (D.space 0 i) (D.space 0 (i+1)) (pointDatum 𝔪.ResidueRing) ()

include z in
/-- Finite dimensionality is needed only on the fixed principal level
when applying the Hilbert–Schmidt error estimate. -/
theorem finite_level : Module.Finite ℂ (D.level 𝔪 0) :=
  (D.space 0 0).finite_levelSpace (((D.edge_up z o H h 0 0 (by omega)).1 false).1)
    ⟨J B T 𝔪 0, IsLevel.isOpen⟩

end Colmez.RankChain.Triangle
