import ColmezArithmetic.TerminalVacuumCut

/-!
# Cancelling the common local factor of a glued pair

Projecting a pair to the spherical vectors leaves its zero summand.
Any two subsequent linear maps that factor through these projections
therefore recover their tensor product on the untranslated data.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.Seesaw New.Exchange New.stdLattice
open Matrix GeneralLinearGroup Fintype WeilData Finset SemilocalField
open scoped Classical TensorProduct
namespace Colmez.Terminal
variable {E n l m R T U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype l] [Fintype R] [Fintype T] [Fintype U]
    [DecidableEq l] [DecidableEq R] [DecidableEq T] [DecidableEq U]
    {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [hP : IsSplitLevel P N]
    (i : n ⊕ Unit ≃ R) (k : l ⊕ Unit ≃ T) (j : m ⊕ Unit ≃ U)
    (v : ((stdSpace E R).hom (stdSpace E T)).finitePart)
    (v' : ((stdSpace E T).hom (stdSpace E U)).finitePart)


local notation "V₀" => Space.hom (stdSpace E R) (stdSpace E T)
local notation "V₁" => Space.hom (stdSpace E T) (stdSpace E U)

set_option maxHeartbeats 950000 in
theorem project_pair (hS : IsSplitLevel S N) :
    TensorProduct.map (terminalProjection V₀ P) (terminalProjection V₁ P)
      (translatedPair i k j v v' S N) =
    terminalProjection V₀ P v ⊗ₜ[ℂ] terminalProjection V₁ P v' := by
  have h₀ := LinearMap.ext (project_halves (P := P) V₀ hS)
  have h₁ := LinearMap.ext (project_halves (P := P) V₁ hS)
  rw [h₀, h₁, translatedPair, map_sum, Fintype.sum_eq_single 0]
  · have hc : terminalColumn n (0 : l ⊕ Unit → S → ZMod N) ∘ (k.prodCongr i).symm = 0 := by
      funext a
      simp [terminalColumn,residue_zero]
    have hr : terminalRow m (0 : l ⊕ Unit → S → ZMod N) ∘ (j.prodCongr k).symm = 0 := by
      funext a
      simp [terminalRow,residue_zero]
    rw [TensorProduct.map_tmul, hc, hr, zero_shift, zero_shift]
    rw [show terminalProjection V₀ S (terminalProjection V₀ S v) = terminalProjection V₀ S v from
      Subtype.ext ((V₀).projOn_projOn v.val),
      show terminalProjection V₁ S (terminalProjection V₁ S v') = terminalProjection V₁ S v' from
      Subtype.ext ((V₁).projOn_projOn v'.val)]
  · intro y hy
    rw [TensorProduct.map_tmul,kill_column _ (k.prodCongr i) hS y hy,TensorProduct.zero_tmul]

set_option maxHeartbeats 850000 in
theorem replace_pair (hS : IsSplitLevel S N)
    (A : Module.End ℂ (V₀).finitePart) (B : Module.End ℂ (V₁).finitePart)
    (hA : ∀ d, A (terminalProjection V₀ P d) = A d)
    (hB : ∀ d, B (terminalProjection V₁ P d) = B d) :
    TensorProduct.map A B (translatedPair i k j v v' S N) = A v ⊗ₜ[ℂ] B v' := by
  have hp := congrArg (TensorProduct.map A B) (project_pair (P := P) i k j v v' hS)
  rw [TensorProduct.map_map,
    show A.comp (terminalProjection V₀ P) = A from LinearMap.ext hA,
    show B.comp (terminalProjection V₁ P) = B from LinearMap.ext hB,
    TensorProduct.map_tmul, hA, hB] at hp
  exact hp

end Colmez.Terminal
