import ColmezArithmetic.RankProjectedPair

/-!
# Deriving the local vacuum expansion from lattice data

Joining turns the input frequencies into a single shifted vacuum.
The mixed-denominator estimate then applies and the joined terminal
translations split back into the prescribed marked vacuum pairs.
-/
noncomputable section
open New New.Seesaw New.Exchange New.stdLattice Matrix Fintype New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    [Fact l.N.Prime] (P : ∀ i : Fin (m x/2), G.PairGeometry i)
    (c : ℕ → ℂ)

local notation "e₀" => terminalIdem (s.factorHalf hx l hc)
local notation "a₀" => s.joinedTerminal hx l hc

set_option maxHeartbeats 1400000 in
theorem split_vacuum (i : ℕ) (hi : c (2*i) * c (2*i+1) ≠ 0) (t : s.JointResidues hx l hc i) :
    (s.joinUpper i).leftInverse (vacuumGlue (upperJoint s i) (a₀ i)
      ((upperJoint s i).finHeisenbergOp
        ((pairOrientation (s.characters hx l hc).𝔪).shift (s.jointLift hx l hc i) t)
        (upperJoint s i).vacElem)) =
      (c (2*i) * c (2*i+1))⁻¹ •
        s.vacuumPair hx l hc (s.auxVacua hx l hc c (s.jointVectors hx l hc i t)) i := by
  rw [eq_inv_smul_iff₀ hi, ← map_smul, ← s.join_vacuumPair]
  exact leftInverse_arrowTensor _

set_option maxHeartbeats 2000000 in
theorem projected_expansion (hc₀ : ∀ r < m x, c r ≠ 0) (i : Fin (m x / 2)) :
    ∃ C ≠ (0 : ℂ), G.VacuumExpansion (G.splitEvaluation (G.finiteMap P)) i
      (fun t ↦ s.vacuumPair hx l hc (s.auxVacua hx l hc c (s.jointVectors hx l hc i t)) i) C := by
  let p := P i
  let := p.fin
  let := p.dec
  let 𝔪 := (s.characters hx l hc).𝔪
  let O : Orientation 𝔪 (UpperCells x i) := pairOrientation 𝔪
  have hi := i.isLt
  have hci := mul_ne_zero (hc₀ (2*i.val) (by omega)) (hc₀ (2*i.val+1) (by omega))
  obtain ⟨C,hC,h⟩ := O.finite_cost p.g e₀ p.D p.C (a₀ i) p.integral p.shift p.annihilate
    (s.jointLift hx l hc i) (s.jointLift_spec hx l hc i) (idem_mem_Ô _) (idem_mul_self _)
    (by simp [terminalIdem]) (terminal_supported i) p.preimage p.representatives p.away
    (sideWeight 𝔪) p.denominators (s.joinUpper i).leftInverse
  refine ⟨C * (c (2*i.val) * c (2*i.val+1))⁻¹,mul_ne_zero hC (inv_ne_zero hci),?_⟩
  intro b b'
  let z := G.liftFrequency (2*i.val) b
  let w := G.liftFrequency (2*i.val+1) b'
  obtain ⟨d,hd,hd',ht⟩ := h (joinedShift (residueDisplacement 𝔪 z) (residueDisplacement 𝔪 w))
    (joined_denominator 𝔪 z w) (joined_off 𝔪 (s.terminal_away hx l hc) z w)
  refine ⟨d,?_,hd',?_⟩
  · simpa only [UpperCells,PairCells,card_prod,card_sum] using hd
  · rw [splitEvaluation,finiteMap,dite_eq_left hi]
    unfold shiftedVacuum
    rw [arrowProduct_auxiliary]
    refine ht.trans ?_
    rw [mul_smul,Finset.smul_sum (r := (c (2*i.val) * c (2*i.val+1))⁻¹)]
    refine congrArg (fun v : s.PairData i ↦ C • v) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [smul_comm (c (2*i.val) * c (2*i.val+1))⁻¹]
    exact congrArg (fun v : s.PairData i ↦ d t • v) (split_vacuum c i hci t)

end Colmez.ChosenBottom.Stage.GradedRow
