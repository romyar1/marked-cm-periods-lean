import ColmezArithmetic.TerminalMotion
import Lib.Adelic.AutomorphicForms.PAdicGauge

/-!
# Integrality of the local factors in the source translation

The split-place criterion adapts lines 191–201 of Axiom Math,
New/UpperBound/Objects/Columns.lean, revision c578e9b1 under Apache 2.0.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf SemilocalField Matrix
open scoped Classical
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {P : Finset (FinPlace E)}
    {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N] (i : n ⊕ Unit ≃ R)

omit [Fact N.Prime] in
theorem integral_of_split {k : Gf E R} (hk : atPlaces P k ∈ intGL R O) :
    k ∈ integralAbove R N := by
  intro w hw
  have h (u : FinPlace E) (hu : u ∈ P) : k.atPlace u ∈ localIntGL R u :=
    let ⟨a,b⟩ := mem_intGL.1 hk
    mem_intGL.2 ⟨fun r s => a r s ⟨u,hu⟩ ⟨⟩,fun r s => b r s ⟨u,hu⟩ ⟨⟩⟩
  exact ((Λ.natCast_mem_iff w).mp hw).elim (h w) (atPlace_star_mem_iff.1 <| h _ ·)

omit [Fact N.Prime] in
theorem embed_integral (u : GL (n ⊕ Unit) (O (F := LocProd P))) :
    Λ.terminalEmbed (reindexGL i (inclGL u)) ∈ integralAbove R N := by
  apply integral_of_split (P := P)
  rw [atPlaces_terminalEmbed]
  exact ⟨reindexGL i u,Units.ext (Matrix.ext fun _ _ => rfl)⟩

theorem project_integral (g k : Gf E R) (hk : project (P := P) i g k ∈ mirabolic) :
    g⁻¹ * k * g ∈ integralAbove R N := by
  obtain ⟨u,_,hu⟩ := hk
  have he := congrArg (reindexGL i) hu
  rw [project,MulEquiv.apply_symm_apply] at he
  apply integral_of_split (P := P)
  rw [← he]
  exact ⟨reindexGL i u,Units.ext (Matrix.ext fun _ _ => rfl)⟩

def dualBasis (S : Finset (FinPlace E)) : Gf E R :=
  basis (P := P) i S * Λ.terminalEmbed (reindexGL i Λ.diagNInv)

theorem dual_complement (S : Finset (FinPlace E)) :
    dualBasis (P := P) i S = (basis (P := P) i (P \ S))⁻¹ := by
  have he := basis_complement (P := P) i S
  apply mul_right_cancel (b := (basis (P := P) i S)⁻¹)
  exact he.symm

end Colmez.Terminal
