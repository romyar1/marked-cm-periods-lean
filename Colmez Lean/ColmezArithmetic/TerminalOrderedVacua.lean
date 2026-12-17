import ColmezArithmetic.TerminalVacuumCoords

/-!
# The projected two-edge tensor on the original matrix spaces

The calculation adapts lines 531–570 of Axiom Math,
New/UpperBound/Objects/Columns.lean, revision c578e9b1, Apache 2.0.
The three relabellings can be used without changing the ambient spaces.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.Seesaw New.Exchange New.stdLattice
open Matrix GeneralLinearGroup Fintype WeilData Finset SemilocalField
open scoped Classical TensorProduct
namespace Colmez.Terminal
variable {E n l m R T U : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [Fintype l] [Fintype m] [Fintype R] [Fintype T] [Fintype U]
    [DecidableEq n] [DecidableEq l] [DecidableEq m] [DecidableEq R] [DecidableEq T] [DecidableEq U]
    {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [hP : IsSplitLevel P N]
    (i : n ⊕ Unit ≃ R) (k : l ⊕ Unit ≃ T) (j : m ⊕ Unit ≃ U)
    (v : ((stdSpace E R).hom (stdSpace E T)).finitePart)
    (v' : ((stdSpace E T).hom (stdSpace E U)).finitePart)

def translatedPair (S : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime] :
    ((stdSpace E R).hom (stdSpace E T)).finitePart ⊗[ℂ]
      ((stdSpace E T).hom (stdSpace E U)).finitePart :=
  ∑ y : l ⊕ Unit → S → ZMod N,
    heisenbergFinPart _ (terminalColumn n y ∘ (k.prodCongr i).symm)
      (terminalProjection _ S v) ⊗ₜ[ℂ]
    heisenbergFinPart _ (terminalRow m y ∘ (j.prodCongr k).symm)
      (terminalProjection _ S v')

omit [DecidableEq R] [DecidableEq T] [DecidableEq U] in
set_option maxHeartbeats 600000 in
theorem translated_kernel (hS : IsSplitLevel S N) (A : T × R → 𝔸f E) (B : U × T → 𝔸f E) :
    ∑ y : l ⊕ Unit → S → ZMod N,
        schrodingerAct P (terminalColumn n y ∘ (k.prodCongr i).symm) (boxIndicator _ P) A *
        schrodingerAct P (terminalRow m y ∘ (j.prodCongr k).symm) (boxIndicator _ P) B =
      ∑ z : l ⊕ Unit → P → ZMod N,
        hP.lastColDatum z ((vecToMatrix (A ∘ k.prodCongr i)).map (evalPlaces P) * (hP.diagN n S).val) *
        hP.charDatum z ((hP.diagN m (P \ S)).val * (vecToMatrix (B ∘ j.prodCongr k)).map (evalPlaces P)) := by
  simp only [act_coords]
  rw [hP.terminal_translate hS,gluedDatum_eq_sum]

set_option maxHeartbeats 1500000 in
theorem translatedPair_eq (hS : IsSplitLevel S N) :
    translatedPair i k j v v' S N =
      ∑ z : l ⊕ Unit → P → ZMod N,
        hP.edgeOp (relabel i k (fun M => hP.lastColDatum z (M * (hP.diagN n S).val))) v ⊗ₜ[ℂ]
        hP.edgeOp (relabel k j (fun M => hP.charDatum z ((hP.diagN m (P \ S)).val * M))) v' := by
  let F (y : l ⊕ Unit → S → ZMod N) :=
    schrodingerAct P (terminalColumn n y ∘ (k.prodCongr i).symm) (boxIndicator _ P)
  let G (y : l ⊕ Unit → S → ZMod N) :=
    schrodingerAct P (terminalRow m y ∘ (j.prodCongr k).symm) (boxIndicator _ P)
  let F' (z : l ⊕ Unit → P → ZMod N) (A : T × R → 𝔸f E) : ℂ :=
    hP.lastColDatum z ((vecToMatrix (A ∘ k.prodCongr i)).map (evalPlaces P) * (hP.diagN n S).val)
  let G' (z : l ⊕ Unit → P → ZMod N) (B : U × T → 𝔸f E) : ℂ :=
    hP.charDatum z ((hP.diagN m (P \ S)).val * (vecToMatrix (B ∘ j.prodCongr k)).map (evalPlaces P))
  have h_kernel : ∑ y, F y ⊗ₜ[ℂ] G y = ∑ z, F' z ⊗ₜ G' z := by
    refine sub_eq_zero.1
      (tensor_eq_zero_of_separating (f := .proj) funext _ fun A ↦ funext fun B ↦ ?_)
    simp [sub_eq_zero]
    exact translated_kernel (P := P) i k j hS A B
  have h_supp (y : S → ZMod N) :
      (idem S + star (idem S)) * residueOverN y = residueOverN y ∧
      (idem S + star (idem S)) * star (residueOverN y) = star (residueOverN y) := by
    grind [idem_mul_star hS.terminalApart, idem_mul_residueOverN, star_mul']
  let applyModel := TensorProduct.map
    ((ContinuousLinearMap.apply ℂ _ v.val).toLinearMap ∘ₗ Space.schrodingerOp _ P)
    ((ContinuousLinearMap.apply ℂ _ v'.val).toLinearMap ∘ₗ Space.schrodingerOp _ P)
  apply Module.Flat.tensorProduct_mapIncl_injective_of_left
  calc
    _ = applyModel (∑ y, F y ⊗ₜ G y) := by
      -- A translated indicator gives a translate of the projection on vacua, and this projection
      -- is the same for `P` and `S`.
      simp [applyModel, F, G, translatedPair, terminalColumn, terminalRow, hP.terminal_idem hS, h_supp,
        hS.terminal_product_zero, mul_comm (residueOverN _), projOn, finHeisenbergOp, semichar,
        idem_conjClosure_eq_add_star, schrodingerOp_schrodingerAct_boxIndicator,
        terminalApart (N := N), Pi.smul_def, apply_ite, dotProduct, Function.comp_def]
    _ = applyModel (∑ z, F' z ⊗ₜ G' z) := congrArg applyModel h_kernel
    _ = _ := by
      simp [applyModel, F', G', edgeOp, relabel, Function.comp_def, vecToMatrix]
      rfl

end Colmez.Terminal
