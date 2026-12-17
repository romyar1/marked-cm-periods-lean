import ColmezArithmetic.TerminalOrderedVacua

/-!
# Vacuum projection detects the zero residue

Both choices of half of a split prime have the same vacuum projection.
A column translation with a nonzero residue is killed by this projection,
even after the permutation to the original row order.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.Seesaw New.Exchange New.stdLattice
open Matrix GeneralLinearGroup Fintype WeilData Finset SemilocalField
open scoped Classical TensorProduct
namespace Colmez.Terminal
variable {E : Type} [Field E] [CMType E] {P S : Finset (FinPlace E)}
    {N : ℕ} [Fact N.Prime] [hP : IsSplitLevel P N]

omit [Fact N.Prime] in
theorem split_closure (hS : IsSplitLevel S N) :
    (P : Set (FinPlace E)).conjClosure = (S : Set (FinPlace E)).conjClosure := by
  ext w
  exact (hP.natCast_mem_iff w).symm.trans (hS.natCast_mem_iff w)

theorem integral_residue (y : P → ZMod N)
    (h : idem (P : Set (FinPlace E)).conjClosure * (-residueOverN y) ∈ Ô E) : y = 0 := by
  have hi : idem P * (0 - residueOverN y) ∈ Ô E := by
    rw [zero_sub, idem_mul_mem_Ô]
    exact fun w hw => (idem_mul_mem_Ô.mp h) w (.inl hw)
  have he := (terminal_reduction_iff (x := 0) (c := y) (u := 0) (by simp)).mpr hi
  exact he.symm.trans (map_zero _)

omit hP in
theorem residue_zero : residueOverN (0 : P → ZMod N) = 0 := by
  ext w
  simp

omit hP in
theorem outside_column {a b c : Type} (e : a × (b ⊕ Unit) ≃ c)
    (hS : IsSplitLevel S N) (y : a → S → ZMod N) (hy : y ≠ 0) :
    terminalColumn b y ∘ e.symm ∉ integralBox c (S : Set (FinPlace E)).conjClosure := by
  intro h
  apply hy
  funext i
  apply integral_residue
  simpa [terminalColumn] using (mem_integralBox.mp h) (e (i, .inr ()))

variable {R : Type} [Fintype R] [DecidableEq R] {s : R → ℤˣ} [WeilData E]
    (V : Space E R s)

omit [Fact N.Prime] in
theorem project_halves (hS : IsSplitLevel S N) (v : V.finitePart) :
    terminalProjection V P v = terminalProjection V S v := by
  ext1
  change V.projOn P v.val = V.projOn S v.val
  refine Heisenberg.IsVacuum.ext ?_
  intro x
  simp only [projOn_val,split_closure (P := P) hS]

omit hP in
theorem kill_column {a b : Type} (e : a × (b ⊕ Unit) ≃ R)
    (hS : IsSplitLevel S N) (y : a → S → ZMod N) (hy : y ≠ 0) (v : V.finitePart) :
    terminalProjection V S (heisenbergFinPart V (terminalColumn b y ∘ e.symm)
      (terminalProjection V S v)) = 0 := by
  ext1
  change V.projOn S (V.finHeisenbergOp _ (V.projOn S v.val)) = 0
  rw [V.projOn_finHeisenbergOp (V.projOn_projOn _), boxIndicator, ite_eq_right_iff.mpr,
    zero_smul]
  exact fun h => (outside_column e hS y hy h).elim

omit hP [Fact N.Prime] in
theorem zero_shift (v : V.finitePart) :
    heisenbergFinPart V 0 (terminalProjection V P v) = terminalProjection V P v := by
  ext1
  change V.finHeisenbergOp 0 (V.projOn P v.val) = V.projOn P v.val
  simpa only [smul_zero] using V.finHeisenbergOp_projOn (S := P) (zero_mem _) v.val

end Colmez.Terminal
