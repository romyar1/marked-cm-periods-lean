import ColmezArithmetic.RankGluedShift
import ColmezArithmetic.RankRegroupGluing

/-!
# The actual external tensor of the integral

A tuple chooses the auxiliary vector on every pair of arrows.
The independent terminal gluing indices carry no coefficients.
Summing them out recovers the tensor used for the local theta
calculation, with all auxiliary coefficients unchanged.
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
    {T : ℕ → Type} (z : ∀ i, T i → s.AuxVector)

abbrev AuxChoice (x : ℕ) (T : ℕ → Type) := ∀ i : Fin (m x / 2), T i

abbrev selectedVacua (t : AuxChoice x T) : ∀ r, s.EdgeData r :=
  GradedRow.assemble (fun i y ↦ s.auxVacua hx l hc c (z i y)) t

abbrev TerminalChoice := ∀ i : Fin (m x / 2), s.GlueIndex hx l hc i

def allShifts (t : AuxChoice x T) (y : s.TerminalChoice hx l hc) (r : ℕ) : Cells x r → 𝔸f s.L :=
  if h : r/2 < m x/2 then
    s.pairShift hx l hc (z (r/2) (t ⟨r/2,h⟩)) (r/2) (y ⟨r/2,h⟩) r
  else 0

def externalShifts (p : s.External hx l (AuxChoice x T)) : s.Displacements :=
  s.allShifts hx l hc z p.1 (s.gluingOrder hx l hc p.2)

omit [Fact l.N.Prime] [WeilData s.L] in
set_option maxHeartbeats 1300000 in
theorem allShifts_pair (t : AuxChoice x T) (y : s.TerminalChoice hx l hc) (i : Fin (m x/2))
    (r : ℕ) (hr : r / 2 = i.val) :
    s.allShifts hx l hc z t y r = s.pairShift hx l hc (z i (t i)) i (y i) r := by
  have hl : r / 2 < m x / 2 := hr.trans_lt i.isLt
  rw [allShifts,dite_eq_left hl]
  exact congrArg (fun k : Fin (m x / 2) ↦ s.pairShift hx l hc (z k (t k)) k (y k) r)
    (show (⟨r / 2,hl⟩ : Fin (m x / 2)) = i from Fin.ext hr)

set_option maxHeartbeats 1300000 in
theorem translatedTensor_gluing (t : AuxChoice x T) :
    s.translatedTensor hx l hc (s.selectedVacua hx l hc c z t) =
      ∑ y : s.TerminalChoice hx l hc, TensorChain.pure (s.vacua c (s.allShifts hx l hc z t y))
        (s.diagram hx).m := by
  refine regroup_gluing (S := s.EdgeData) (s.pairingLength hx)
    (s.vacuumPair hx l hc (s.selectedVacua hx l hc c z t))
    (fun i ↦ s.shiftedPair hx l hc c (z i (t i)) i)
    (fun y ↦ s.vacua c (s.allShifts hx l hc z t y)) ?_ ?_
  · intro i
    exact (GradedRow.assemble_pair (hx := hx) (l := l) (hc := hc)
      (fun j y ↦ s.auxVacua hx l hc c (z j y)) t i).trans (s.vacuumPair_shift hx l hc c _ _)
  · intro y i
    unfold vacua
    rw [s.allShifts_pair hx l hc z t y i (2*i.val) (by omega),
      s.allShifts_pair hx l hc z t y i (2*i.val+1) (by omega)]
    rfl

set_option maxHeartbeats 1300000 in
theorem external_weighted [∀ i, Fintype (T i)] (w : AuxChoice x T → ℂ) :
    LiftSum.weighted (s.diagram hx).m (fun p : s.External hx l (AuxChoice x T) ↦ w p.1)
      (fun p ↦ s.vacua c (s.externalShifts hx l hc z p)) =
      s.translatedSum hx l hc w (s.selectedVacua hx l hc c z) := by
  rw [LiftSum.weighted,Fintype.sum_prod_type,translatedSum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [s.translatedTensor_gluing hx l hc c z t, Finset.smul_sum]
  exact Fintype.sum_equiv (s.gluingOrder hx l hc) _ _ (fun _ ↦ rfl)

end Colmez.ChosenBottom.Stage
