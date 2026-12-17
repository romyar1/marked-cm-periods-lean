import ColmezArithmetic.SeesawPoleMatrix
import ColmezArithmetic.RankProjectedPair

/-!
# Marked entries determine the terminal coset representatives

The coordinate test is applied on the original row spaces. Reordering
the free middle row gives an equivalence of residue labels, so it
does not alter the number or multiplicity of the summands.
-/
noncomputable section
open New Matrix New.stdLattice New.Seesaw New.Exchange New.Space NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain Terminal Colmez.Seesaw
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (i : ℕ)

local notation "S₀" => s.factorHalf hx l hc
local notation "a₀" => s.distinguishedRow hx (2*i)
local notation "b₀" => s.distinguishedRow hx (2*i+2)

def poleLabel : s.GlueIndex hx l hc i ≃ (Rows x (2*i+1) → ↥S₀ → ZMod l.N) :=
  Equiv.arrowCongr (s.rowCompact hx (2*i+1)) (Equiv.refl _)

set_option maxHeartbeats 1000000 in
theorem poleLabel_apply (y : s.GlueIndex hx l hc i) :
    s.joinedTerminal hx l hc i y = polePair a₀ b₀ (s.poleLabel hx l hc i y) := by
  ext ⟨r|r,k⟩ : 1
  · obtain ⟨r',rfl⟩ := (s.rowCompact hx (2*i)).surjective r
    rw [← s.rowCompact_last hx (2*i)]
    cases r' with
    | inl j => simp [joinedTerminal,joinedShift,columnShift,terminalColumn,polePair]
    | inr u => cases u; simp [joinedTerminal,joinedShift,columnShift,terminalColumn,polePair,poleLabel]
  · obtain ⟨r',rfl⟩ := (s.rowCompact hx (2*i+2)).surjective r
    rw [← s.rowCompact_last hx (2*i+2)]
    cases r' with
    | inl j => simp [joinedTerminal,joinedShift,rowShift,terminalRow,polePair]
    | inr u => cases u; simp [joinedTerminal,joinedShift,rowShift,terminalRow,polePair,poleLabel]

variable [Fact l.N.Prime] (g : Gf s.L (UpperCells x i))


theorem pole_preimage (hg : PoleMatrix a₀ b₀ S₀ l.N g) (y : s.GlueIndex hx l hc i) :
    g⁻¹.val.val *ᵥ s.joinedTerminal hx l hc i y ∈ stdLattice s.L (UpperCells x i) := by
  let := s.factorHalf_split hx l hc
  rw [s.poleLabel_apply]
  exact PoleMatrix.preimage a₀ b₀ S₀ l.N g hg _

theorem pole_representatives (hg : PoleMatrix a₀ b₀ S₀ l.N g) (w : UpperCells x i → 𝔸f s.L) (hw : w ∈ stdLattice s.L _) :
    ∃! y, terminalIdem S₀ • (g.val.val *ᵥ w) - s.joinedTerminal hx l hc i y ∈ stdLattice s.L _ := by
  let := s.factorHalf_split hx l hc
  obtain ⟨y,hy,hu⟩ := PoleMatrix.classes a₀ b₀ S₀ l.N g hg w hw
  let e := s.poleLabel hx l hc i
  refine ⟨e.symm y,?_,fun z hz ↦ ?_⟩
  · dsimp only
    rw [s.poleLabel_apply,show s.poleLabel hx l hc i (e.symm y) = y from e.apply_symm_apply y]
    exact hy
  · dsimp only at hz
    rw [s.poleLabel_apply] at hz
    exact e.injective ((hu _ hz).trans (e.apply_symm_apply y).symm)

end Colmez.ChosenBottom.Stage
