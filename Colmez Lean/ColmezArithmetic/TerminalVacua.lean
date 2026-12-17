import ColmezArithmetic.TerminalPoles

/-!
# The two-edge vacuum tensor in the split Schrödinger model

Adapted from Axiom Math, New/UpperBound/Objects/Columns.lean,
lines 116–131 and 531–570, revision c578e9b1, Apache 2.0.
-/
noncomputable section
namespace New
open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
open scoped TensorProduct
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

open scoped Classical in
variable (n n' P N m) in
/-- For a double lift, the sum over the vectors `y / N` with at most simple poles at `P`, modulo
integral vectors, of the translation of the first datum by the last column `-y / N` and of the
second by the last row `-ȳ / N`. -/
def Seesaw.terminalGluing : Module.End ℂ
    (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart ⊗[ℂ]
      ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :=
  ∑ y : n' → P → ZMod N,
    TensorProduct.map (heisenbergFinPart _ (terminalColumn n y)) (heisenbergFinPart _ (terminalRow m y))

/-- The projection `V.projOn S` on the vacuum at the places of `S` and their conjugates, restricted
to the finite part of the data space of `V`. -/
abbrev Space.terminalProjection {s : n → ℤˣ} (V : Space E n s) (S : Set (FinPlace E)) :
    Module.End ℂ V.finitePart :=
  (V.projOn S).toLinearMap.restrict fun _ ↦ projOn_mem_finitePart

namespace IsSplitLevel
open scoped Classical in
set_option maxHeartbeats 1100000 in
lemma terminalGluing_eq_sum_edgeOp [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart)
    (v' : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :
    terminalGluing n n' S N m
        (terminalProjection ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')) S v ⊗ₜ[ℂ]
          terminalProjection ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))) S v') =
      ∑ z : n' → P → ZMod N,
        hP.edgeOp (fun T : Matrix n' (n ⊕ Unit) (LocProd P) ↦
            hP.lastColDatum z (T * (hP.diagN n S).val)) v ⊗ₜ[ℂ]
          hP.edgeOp (fun R : Matrix (m ⊕ Unit) n' (LocProd P) ↦
            hP.charDatum z ((hP.diagN m (P \ S)).val * R)) v' := by
  -- Both sides come from tensors of functions, and these tensors have the same values.
  let F (y : n' → S → ZMod N) := schrodingerAct P (terminalColumn n y) (boxIndicator _ P)
  let G (y : n' → S → ZMod N) := schrodingerAct P (terminalRow m y) (boxIndicator _ P)
  let F' (z : n' → P → ZMod N) (T : n' × (n ⊕ Unit) → 𝔸f E) : ℂ :=
    hP.lastColDatum z ((vecToMatrix T).map (evalPlaces P) * (hP.diagN n S).val)
  let G' (z : n' → P → ZMod N) (R : (m ⊕ Unit) × n' → 𝔸f E) : ℂ :=
    hP.charDatum z ((hP.diagN m (P \ S)).val * (vecToMatrix R).map (evalPlaces P))
  have h_kernel : ∑ y, F y ⊗ₜ[ℂ] G y = ∑ z, F' z ⊗ₜ G' z := by
    refine sub_eq_zero.1
      (tensor_eq_zero_of_separating (f := .proj) funext _ fun T ↦ funext fun R ↦ ?_)
    simpa [sub_eq_zero, gluedDatum_eq_sum] using hP.terminal_translate hS T R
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
      simp [applyModel, F, G, terminalGluing, terminalColumn, terminalRow, hP.terminal_idem hS, h_supp,
        hS.terminal_product_zero, mul_comm (residueOverN _), projOn, finHeisenbergOp, semichar,
        idem_conjClosure_eq_add_star, schrodingerOp_schrodingerAct_boxIndicator,
        terminalApart (N := N), Pi.smul_def, apply_ite, dotProduct]
    _ = applyModel (∑ z, F' z ⊗ₜ G' z) := congrArg applyModel h_kernel
    _ = _ := by simp [applyModel, F', G', edgeOp, Function.comp_def]

end IsSplitLevel
end New
