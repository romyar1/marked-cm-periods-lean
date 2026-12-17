import Lib.Adelic.Unitary.RationalPoints
import Lib.Adelic.Unitary.CongruenceLevels
import Lib.Weil.Periods.Grading

/-!
# Global and finite adelic groups under a change of labels

Reduction commutes with relabelling, so every product principal level
maps to its counterpart. The same statement for rational points follows
from conjugating by the relabelled point of the space.
-/

noncomputable section
open New New.Space NumberField Matrix
open scoped Classical

namespace Colmez.RankChain.Relabel

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') {ε : ι → ℤˣ} (V : Space E ι ε)

def finitePart : Gf E ι ≃* Gf E ι' := U.reindex e (submatrix_one_equiv e.symm)

theorem integral {g : Gf E ι} (hg : g ∈ stdLevel E ι) :
    finitePart e g ∈ stdLevel E ι' :=
  mem_stdLevel.mpr fun i j ↦ mem_stdLevel.mp hg (e.symm i) (e.symm j)

theorem reduce (v : FinPlace E) (g : stdLevel E ι) :
    stdLevel.reduceAt v ⟨finitePart e g.val, integral e g.prop⟩ =
      reindexGL e (stdLevel.reduceAt v g) := by
  apply Units.ext
  exact Matrix.ext fun _ _ ↦ rfl

theorem principal {P : Type} {w : P → FinPlace E} {g : Gf E ι}
    (hg : g ∈ levelOf w ⊥) : finitePart e g ∈ levelOf w ⊥ := by
  obtain ⟨hg,hred⟩ := mem_levelOf.mp hg
  refine mem_levelOf.mpr ⟨integral e hg, Subgroup.mem_bot.mpr ?_⟩
  funext i
  have he : stdLevel.reduceAt (w i) ⟨g,hg⟩ = 1 := congrFun (Subgroup.mem_bot.mp hred) i
  exact (reduce e (w i) ⟨g,hg⟩).trans ((congrArg (reindexGL e) he).trans (map_one _))

theorem coord (g : G E ε) :
    (V.reindex e rfl).ratCoordMatrix (G.reindex e rfl g) =
      (V.ratCoordMatrix g).submatrix e.symm e.symm := by
  change (reindexGL e V.x).val * (G.reindex e rfl g).adeleMatrix *
      ((reindexGL e V.x)⁻¹).val =
    (V.x.val * g.adeleMatrix * (V.x⁻¹).val).submatrix e.symm e.symm
  rw [← map_inv]
  simp

theorem rational {g : G E ε} (hg : g ∈ V.Γ) : G.reindex e rfl g ∈ (V.reindex e rfl).Γ := by
  refine (V.reindex e rfl).mem_Gamma_iff_range.mpr fun i j ↦ ?_
  change (V.reindex e rfl).ratCoordMatrix (G.reindex e rfl g) i j ∈ toAdele.range
  rw [coord]
  exact V.mem_Gamma_iff_range.mp hg (e.symm i) (e.symm j)

end Colmez.RankChain.Relabel
