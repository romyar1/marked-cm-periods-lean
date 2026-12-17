import ColmezArithmetic.RankDisjointVacua
import ColmezArithmetic.RankPairClear
import ColmezArithmetic.RankRegroupAction

/-!
# The two translated vacua as a sum over terminal displacements

The vector selected at the middle rank is inserted in the marked
column and the marked row. The auxiliary displacement belongs to the
conjugate half of the auxiliary modulus. Its sum with the terminal
displacement has no extra Heisenberg phase.
-/
noncomputable section
open New New.Seesaw New.Exchange New.Space NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain Terminal Colmez.Seesaw
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (c : ℕ → ℂ)

abbrev AuxVector := ∀ r, Cells x r → Ô s.L

def auxShift (z : s.AuxVector) : s.Displacements :=
  fun r ↦ residueDisplacement (s.characters hx l hc).𝔪 (z r)

abbrev auxVacua (z : s.AuxVector) := s.vacua c (s.auxShift hx l hc z)

abbrev GlueIndex (j : ℕ) :=
  RowWidth x (2*j+1) ⊕ Unit → ↥(s.factorHalf hx l hc) → ZMod l.N

def gluingOrder :
    Arch.Gluing (Rows x) (InfinitePlace s.L) (s.diagram hx).m l.N ≃
      ∀ i : Fin (m x / 2), s.GlueIndex hx l hc i := by
  rw [(s.grid hx).1]
  let e : InfinitePlace s.L ≃ ↥(s.factorHalf hx l hc) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]
    exact (RankScalar.card_places l.terminal.prime l.terminal.stageSplit (s.branch hx l hc).norm).symm)
  exact Equiv.piCongrRight fun i ↦
    Equiv.arrowCongr (s.rowCompact hx (2*i.val+1)).symm (Equiv.arrowCongr e (Equiv.refl _))

def columnShift (j : ℕ) (y : s.GlueIndex hx l hc j) : Cells x (2*j) → 𝔸f s.L :=
  terminalColumn (RowWidth x (2*j)) y ∘
    ((s.rowCompact hx (2*j+1)).prodCongr (s.rowCompact hx (2*j))).symm

def rowShift (j : ℕ) (y : s.GlueIndex hx l hc j) : Cells x (2*j+1) → 𝔸f s.L :=
  terminalRow (RowWidth x (2*j+2)) y ∘
    ((s.rowCompact hx (2*j+2)).prodCongr (s.rowCompact hx (2*j+1))).symm

def pairShift (z : s.AuxVector) (j : ℕ) (y : s.GlueIndex hx l hc j) : s.Displacements :=
  (Pi.single (2*j) (s.columnShift hx l hc j y) + Pi.single (2*j+1) (s.rowShift hx l hc j y)) +
    s.auxShift hx l hc z

abbrev shiftedPair (z : s.AuxVector) (j : ℕ) (y : s.GlueIndex hx l hc j) : s.PairData j :=
  let d := s.vacua c (s.pairShift hx l hc z j y)
  d (2*j) ⊗ₜ[ℂ] d (2*j+1)

set_option maxHeartbeats 1300000 in
omit [Fact l.N.Prime] in
theorem projected_vacuum (z : s.AuxVector) {r : ℕ} (u : Cells x r → 𝔸f s.L)
    (hu : ∀ i, terminalIdem (s.factorHalf hx l hc) * u i = u i) :
    heisenbergFinPart _ u
      (terminalProjection (s.arrowSpace r) (s.factorHalf hx l hc) (s.auxVacua hx l hc c z r)) =
      s.vacuumDatum (c r) (u + s.auxShift hx l hc z r) := by
  apply Subtype.ext
  exact terminal_shift (s.arrowSpace r) u (s.auxShift hx l hc z r) hu
    (zero_auxiliary (s.characters hx l hc).𝔪 (s.terminal_away hx l hc) (z r)) (c r)

set_option maxHeartbeats 1300000 in
theorem vacuumPair_shift (z : s.AuxVector) (j : ℕ) :
    s.vacuumPair hx l hc (s.auxVacua hx l hc c z) j =
      ∑ y, s.shiftedPair hx l hc c z j y := by
  unfold vacuumPair translatedPair
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hl := s.projected_vacuum hx l hc c z (s.columnShift hx l hc j y) (by
    intro i
    unfold columnShift terminalColumn
    simp only [Function.comp_apply]
    split <;> simp [pole_supported])
  have hr := s.projected_vacuum hx l hc c z (s.rowShift hx l hc j y) (by
    intro i
    unfold rowShift terminalRow
    simp only [Function.comp_apply]
    split <;> simp [star_pole_supported])
  have h₀ : 2*j ≠ 2*j+1 := by omega
  simp only [shiftedPair,vacua,pairShift,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h₀,
    Pi.single_eq_of_ne (Ne.symm h₀),add_zero,zero_add]
  exact congrArg₂ (fun f g ↦ f ⊗ₜ[ℂ] g) hl hr

end Colmez.ChosenBottom.Stage
