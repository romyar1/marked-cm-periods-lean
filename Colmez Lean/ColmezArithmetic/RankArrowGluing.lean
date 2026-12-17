import ColmezArithmetic.SeesawJoinedVacua
import ColmezArithmetic.SeesawPairOrientation
import ColmezArithmetic.RankTripleMap
import ColmezArithmetic.RankGluedShift

/-!
# The terminal neighbor translation on the original upper coordinates

Joining the separate arrow data identifies the entire tensor sum
with the finite Heisenberg sum on the definite pair. Lifted residue
coordinates are chosen once before either summation.
-/
noncomputable section
open New New.Seesaw New.Exchange New.Space NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain Terminal Colmez.Seesaw GradedRow
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (c : ℕ → ℂ)
    (j : ℕ)

abbrev UpperCells (x j : ℕ) :=
  PairCells (Rows x (2*j)) (Rows x (2*j+1)) (Rows x (2*j+2))

abbrev JointResidues := UpperCells x j → (s.characters hx l hc).𝔪.ResidueRing

def jointLift (d : s.JointResidues hx l hc j) : UpperCells x j → Ô s.L :=
  ((s.characters hx l hc).𝔪.reduction_surjective.comp_left d).choose

omit [Fact l.N.Prime] [WeilData s.L] in
theorem jointLift_spec (d : s.JointResidues hx l hc j) :
    (s.characters hx l hc).𝔪.reduction ∘ s.jointLift hx l hc j d = d :=
  ((s.characters hx l hc).𝔪.reduction_surjective.comp_left d).choose_spec

def jointVectors (d : s.JointResidues hx l hc j) : s.AuxVector :=
  Pi.single (2*j) (fun q ↦ s.jointLift hx l hc j d (.inl q.2,q.1)) +
    Pi.single (2*j+1) (fun q ↦ s.jointLift hx l hc j d (.inr q.1,q.2))

def joinedTerminal (y : s.GlueIndex hx l hc j) : UpperCells x j → 𝔸f s.L :=
  joinedShift (s.columnShift hx l hc j y) (s.rowShift hx l hc j y)

abbrev joinUpper : s.PairData j →ₗ[ℂ] 𝒮 (upperJoint s j) :=
  arrowTensor (V := stdSpace s.L (Rows x (2*j))) (V' := stdSpace s.L (Rows x (2*j+1)))
    (V'' := stdSpace s.L (Rows x (2*j+2)))

omit [Fact l.N.Prime] in
set_option maxHeartbeats 1500000 in
theorem join_shifted (z : s.AuxVector) (y : s.GlueIndex hx l hc j) :
    s.joinUpper j (s.shiftedPair hx l hc c z j y) =
      (c (2*j) * c (2*j+1)) • (upperJoint s j).finHeisenbergOp (s.joinedTerminal hx l hc j y)
        ((upperJoint s j).finHeisenbergOp
          (joinedShift (s.auxShift hx l hc z (2*j)) (s.auxShift hx l hc z (2*j+1)))
          (upperJoint s j).vacElem) := by
  have h₀ : 2*j ≠ 2*j+1 := by omega
  simp only [shiftedPair,vacua,pairShift,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h₀,
    Pi.single_eq_of_ne (Ne.symm h₀),add_zero,zero_add]
  refine joined_vacua _ _ (s.terminal_away hx l hc) _ _ (Set.disjoint_left.mpr fun {_} hw ↦ (s.row_split hx l hc).star_notMem _ hw)
    (s.columnShift hx l hc j y) (s.rowShift hx l hc j y) ?_ ?_ ?_ (z (2*j)) (z (2*j+1)) _ _
  · funext i
    simp only [columnShift,terminalColumn,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp [idem_mul_residueOverN]
  · intro i
    simp only [columnShift,terminalColumn,Function.comp_apply]
    split <;> simp [pole_supported]
  · intro i
    simp only [rowShift,terminalRow,Function.comp_apply]
    split <;> simp [star_pole_supported]

set_option maxHeartbeats 1800000 in
theorem join_vacuumPair (d : s.JointResidues hx l hc j) :
    s.joinUpper j (s.vacuumPair hx l hc (s.auxVacua hx l hc c (s.jointVectors hx l hc j d)) j) =
      (c (2*j) * c (2*j+1)) • vacuumGlue (upperJoint s j) (s.joinedTerminal hx l hc j)
        ((upperJoint s j).finHeisenbergOp
          ((pairOrientation (s.characters hx l hc).𝔪).shift (s.jointLift hx l hc j) d)
          (upperJoint s j).vacElem) := by
  rw [s.vacuumPair_shift,map_sum,vacuumGlue_apply,Finset.smul_sum,pairOrientation_shift]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [s.join_shifted]
  have h₀ : 2*j ≠ 2*j+1 := by omega
  simp only [auxShift,jointVectors,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h₀,
    Pi.single_eq_of_ne (Ne.symm h₀),add_zero,zero_add]

end Colmez.ChosenBottom.Stage
