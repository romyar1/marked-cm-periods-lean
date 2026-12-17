import ColmezArithmetic.TerminalCharacter
import Lib.General.Algebra.LevelModulus
import Lib.Weil.MixedModel.NamedData

/-!
# The local Schrödinger operator on finite data

Adapted from Axiom Math, New/UpperBound/Objects/Columns.lean,
lines 143–148 and 284–353, revision c578e9b1, under Apache 2.0.
The local operator is linear on all functions. Covariance is proved
on residue data, whose adelic realizations are Schwartz–Bruhat.
-/
noncomputable section
namespace New.IsSplitLevel
open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]

def edgeOp [WeilData E] [_h : IsSplitLevel P N] : (Matrix n' n (LocProd P) → ℂ) →ₗ[ℂ]
    Module.End ℂ ((stdSpace E n).hom (stdSpace E n')).finitePart :=
  LinearMap.mk₂ ℂ
    (fun Ψ v ↦ ⟨_, schrodingerOp_mem_finitePart P (Ψ ∘ fun T ↦ (vecToMatrix T).map (evalPlaces P))
      v.2⟩)
    (by simp [Pi.add_comp]) (by simp [Pi.smul_comp]) (by simp) (by simp)

omit [CMType E] [DecidableEq n] [DecidableEq n'] in
lemma terminal_residue [NumberField E] [NumberField.IsCMField E] {P : Finset (FinPlace E)}
    [h : IsSplitLevel P N] (f : Matrix n' n (P → ZMod N) → ℂ) :
    (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦ (vecToMatrix T).map (evalPlaces P)) =
    residueDatum (fun w : P ↦ w.1) fun T : (w : P) → Matrix n' n (ResField w.1) ↦
      f (of fun (i : n') (j : n) (w : P) ↦ residueEquiv w (T w i j)) := by
  classical
  -- The conditions of integrality at `P` agree, and on integral entries so do the residue maps.
  refine funext fun x ↦ .symm (dite_congr ?_ (fun h_int ↦ ?_) (by simp))
  · simpa [mem_O_locProd] using
      ⟨fun h_int i j w hw ↦ h_int w hw i j, fun h_int w hw i j ↦ h_int i j w hw⟩
  · congr!
    exact congrArg _ (dite_eq_left _)

variable [h : IsSplitLevel P N] in
instance terminal_schwartz (f : Matrix n' n (P → ZMod N) → ℂ) :
    IsSchwartzBruhat P (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦
      (vecToMatrix T).map (evalPlaces P)) := by
  simpa [terminal_residue] using
    isSchwartzBruhat_residueDatum (w := fun w : P ↦ w.1) _ (by grind [star_notMem])

lemma terminal_schwartz_mul [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (k : GL n' (LocProd P)) :
    IsSchwartzBruhat P fun T : n' × n → 𝔸f E ↦
      h.liftFn f (k⁻¹.val * (vecToMatrix T).map (evalPlaces P) * g.val) := by
  rw [← atPlaces_terminalEmbed g, ← atPlaces_terminalEmbed k]
  -- The substitution `T ↦ k⁻¹ T g` is multiplication of the vector `T` by an invertible matrix.
  let M := (G.onHom (s := 1) (s' := 1) ((1, terminalEmbed g), 1, terminalEmbed k)).2⁻¹.1
  simpa only [M, onHom_snd_inv_mulVec, vecToMatrix_matrixToVec, Matrix.map_mul, Function.comp_def]
    using!
    (h.terminal_schwartz f).comp_mulVec M

omit [Fact N.Prime] in
lemma terminalDisjoint [h : IsSplitLevel P N] : Set.IsConjDisjoint (E := E) P :=
  Set.disjoint_left.mpr fun _ hp => h.star_notMem _ hp

variable [WeilData E]
set_option maxHeartbeats 750000 in
lemma pairWeilFinite_edgeOp [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (a b : AutChar E) (k : GL n' (LocProd P))
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (h.terminalEmbed g, h.terminalEmbed k)
        (h.edgeOp (h.liftFn f) v) =
      ((edgeChar (b.spaceChar (card n')) (card n') g)⁻¹ *
          edgeChar (a.spaceChar (card n)) (card n) k) •
        h.edgeOp
          (fun T : Matrix n' n (LocProd P) ↦ h.liftFn f (k⁻¹.val * T * g.val)) v := by
  -- Read `g` and `k` on the right as the components at `P` of their lifts; then this is
  -- `pairWeil_schrodingerOp_of_mem_supportedOn`.
  nth_rw 2 3 [← atPlaces_terminalEmbed g, ← atPlaces_terminalEmbed k]
  ext1
  simp [edgeOp, edgeChar, pairWeil_schrodingerOp_of_mem_supportedOn, h.terminalDisjoint,
    terminalEmbed_mem_supportedOn,
    -coe_units_inv, -atPlaces_terminalEmbed]
  -- The two functions of matrices agree, and the two scalars differ only in notation.
  congr 1
  simp [-atPlaces_terminalEmbed, field]

end New.IsSplitLevel
