import Lib.DiscreteSeries.FlenstedJensen.Defs

/-!
# Weights and minors under a relabelling

The threshold subsets of a weight and the positive roots of each
compact factor are carried by the same bijection as the matrix indices.
-/

noncomputable section
open New Matrix
open scoped Classical

namespace Colmez.RankChain.Relabel

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (l : ι → ℤ) (g : Matrix ι ι ℂ)

theorem minor (p : ι → Prop) (p' : ι' → Prop) [DecidablePred p] [DecidablePred p']
    (hp : ∀ i, p' i ↔ p (e.symm i)) :
    principalMinor (g.submatrix e.symm e.symm) p' = principalMinor g p := by
  let f : Subtype p' ≃ Subtype p := e.symm.subtypeEquiv hp
  exact det_submatrix_equiv_self f (toSquareBlockProp g p)

theorem weight :
    weightMinors (l ∘ e.symm) (g.submatrix e.symm e.symm) = weightMinors l g := by
  unfold weightMinors
  congr 1
  funext t
  rw [det_submatrix_equiv_self, minor e g (fun i ↦ t ≤ l i)
    (fun i ↦ t ≤ (l ∘ e.symm) i) (fun _ ↦ Iff.rfl)]

omit [DecidableEq ι] [DecidableEq ι'] in
theorem count (p : ι → Prop) (p' : ι' → Prop) [DecidablePred p] [DecidablePred p']
    (hp : ∀ i, p' i ↔ p (e.symm i)) :
    (Finset.univ.filter p').card = (Finset.univ.filter p).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.symm.subtypeEquiv hp)

omit [DecidableEq ι] [DecidableEq ι'] in
theorem rho (r : ι → ι → Prop) (r' : ι' → ι' → Prop) [DecidableRel r] [DecidableRel r']
    (hr : ∀ i j, r' i j ↔ r (e.symm i) (e.symm j)) :
    twoRho (l ∘ e.symm) r' = twoRho l r ∘ e.symm := by
  funext i
  simp only [twoRho, Function.comp_apply]
  congr 2 <;> apply count e <;> intro j <;> rw [hr]

omit [DecidableEq ι] [DecidableEq ι'] in
theorem param : paramAddRho (l ∘ e.symm) = paramAddRho l ∘ e.symm := by
  funext i
  simp only [paramAddRho, rho e l ⊤ ⊤ (fun _ _ ↦ Iff.rfl)]
  rfl

omit [DecidableEq ι] [DecidableEq ι'] in
theorem lowest (ε : ι → ℤˣ) :
    (toHCParam (ε ∘ e.symm) (l ∘ e.symm)).lowestKType =
      (toHCParam ε l).lowestKType ∘ e.symm := by
  funext i
  simp only [HCParam.lowestKType, toHCParam, param, rho e l (fun i j ↦ ε i = ε j)
    (fun i j ↦ (ε ∘ e.symm) i = (ε ∘ e.symm) j) (fun _ _ ↦ Iff.rfl)]
  rfl

omit [DecidableEq ι] [DecidableEq ι'] in
theorem diag (ε : ι → ℤˣ) :
    blockDiagPart (ε ∘ e.symm) (g.submatrix e.symm e.symm) =
      (blockDiagPart ε g).submatrix e.symm e.symm := rfl

end Colmez.RankChain.Relabel
