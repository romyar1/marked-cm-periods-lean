import ColmezArithmetic.RankRegrade
import ColmezArithmetic.RankReindexGroup
import ColmezArithmetic.RankReindexKernel

/-!
# A test-form pullback and Bessel comparison from one index equivalence

The only information needed about the finite groups is that both are the
principal levels for the same family of places. No comparison of global
quotient measures is required.
-/

noncomputable section
open New New.Space NumberField MeasureTheory Matrix
open scoped Classical

namespace Colmez.RankChain.Relabel
variable {E ι ι' X P : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq X]
    (e : ι ≃ ι') {ε : ι → ℤˣ} (V : Space E ι ε) (l : InfinitePlace E → ι → ℤ)
    {J : Subgroup (Gf E ι)} {J' : Subgroup (Gf E ι')}
    {w : P → FinPlace E} (hJ : J = levelOf w ⊥) (hJ' : J' = levelOf w ⊥)

theorem adelic (x : GInf E ε) (u : Gf E ι) :
    G.reindex e rfl (x,u) = (arch e ε x,finitePart e u) := by
  refine Prod.ext (funext fun _ ↦ Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · rfl
  · rfl

def tests (hJ : J = levelOf w ⊥) (hJ' : J' = levelOf w ⊥) :
    TestChange V (V.reindex e rfl) (typeKernel l ε)
      (typeKernel (fun v ↦ l v ∘ e.symm) (ε ∘ e.symm)) J J' where
  map := (G.reindex e rfl).toMonoidHom
  cont := G.continuous_reindex e rfl
  rational _ hg := rational e V hg
  level u hu := by
    refine ⟨finitePart e u, hJ'.symm ▸ principal e (hJ ▸ hu), ?_⟩
    exact (adelic e (1 : GInf E ε) u).trans
      (congrArg (·, finitePart e u) (funext fun _ ↦ map_one (unitary e ε)))
  arch := arch e ε
  real x := (adelic e x 1).trans (congrArg (arch e ε x, ·) (map_one (finitePart e)))
  haar := arch_volume e ε
  kernel := arch_kernel e ε l

variable {V} {N N' : E} {n n' : ℕ} (Y : Grading V N X n)

def grading (hN : N' = N) (hn : n' = n) : Grading (V.reindex e rfl) N' X n' where
  indexEquiv := ((Equiv.sumCongr (Equiv.refl X) (finCongr hn)).trans Y.indexEquiv).trans e
  gram_eq := by
    subst N' n'
    have h : Equiv.sumCongr (Equiv.refl X) (finCongr (rfl : n = n)) = Equiv.refl _ := by
      ext i
      cases i <;> rfl
    rw [h]
    simp [Space.reindex, Y.gram_eq, gradedGram, gradedBlocks, Matrix.submatrix_submatrix]
  N_ne_zero_and_star_eq := hN.symm ▸ Y.N_ne_zero_and_star_eq
  genericConst := Y.genericConst

variable [Fintype X] [WeilData E]

def bessel (hJ : J = levelOf w ⊥) (hJ' : J' = levelOf w ⊥) (hN : N' = N) (hn : n' = n) :
    BesselChange (tests e V l hJ hJ') Y (grading e Y hN hn) := by
  subst N' n'
  refine GradedChange.besselChange ⟨(G.reindex e rfl).surjective, ?_, rfl⟩
  intro g i j
  change (V.reindex e rfl).ratCoordMatrix (G.reindex e rfl g) _ _ = _
  rw [coord]
  cases i <;> cases j <;> simp [grading]

end Colmez.RankChain.Relabel
