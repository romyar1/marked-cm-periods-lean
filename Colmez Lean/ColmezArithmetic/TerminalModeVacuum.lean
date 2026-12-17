import ColmezArithmetic.TerminalColumnTranslate
import ColmezArithmetic.RankDisjointVacua

/-!
# Fourier modes on the original matrix space

The column is relabelled in the original basis, and its conjugate
acts on the vacuum projection of the finite datum. This formula is
independent of the auxiliary displacement.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.Seesaw New.Exchange New.stdLattice
open Matrix GeneralLinearGroup Fintype WeilData Finset SemilocalField NumberField
open scoped Classical
namespace Colmez.Terminal

variable {E n m R T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [Fintype m] [Fintype R] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq R] [DecidableEq T]
    {P : Finset (FinPlace E)} {N f r : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    (p : ↥P ≃ Fin f) (i : n ⊕ Unit ≃ R) (k : m ⊕ Unit ≃ T) (b : m ⊕ Unit ≃ Fin r)
    (y : Column N f r)

def modeShift : T × R → 𝔸f E :=
  star (terminalColumn n ((columnNumbering p b).symm y)) ∘ (k.prodCongr i).symm

omit [WeilData E] [Fact N.Prime] Λ [Fintype m] [Fintype n] [Fintype R] [Fintype T]
    [DecidableEq m] [DecidableEq n] [DecidableEq R] [DecidableEq T] in
theorem mode_supported (u : T × R) :
    Colmez.Seesaw.terminalIdem P * modeShift p i k b y u = modeShift p i k b y u := by
  simp only [modeShift,Function.comp_apply,Pi.star_apply,terminalColumn]
  split <;> simp [Colmez.Seesaw.star_pole_supported]

local notation "V₀" => Space.hom (stdSpace E R) (stdSpace E T)

omit [DecidableEq n] [DecidableEq m] in
set_option maxHeartbeats 1200000 in
theorem mode_vacuum (v : (V₀).finitePart) :
    Λ.edgeOp (relabel i k (matrixMode p b (residueCharacter p) y)) v =
      heisenbergFinPart V₀ (modeShift p i k b y) (terminalProjection V₀ P v) := by
  let w := modeShift p i k b y
  have he : (relabel i k (matrixMode p b (residueCharacter p) y) ∘
      fun A : T × R → 𝔸f E => (vecToMatrix A).map (evalPlaces P)) =
      schrodingerAct P w (boxIndicator _ P) := by
    funext A
    unfold w modeShift
    rw [act_coords]
    exact column_translate p b y (A ∘ k.prodCongr i)
  have hw : idem (P : Set (FinPlace E)).conjClosure • w = w :=
    funext (mode_supported p i k b y)
  have h0 (u : T × R) : star (w u) * w u = 0 := by
    simp only [w,modeShift, Function.comp_apply, Pi.star_apply, terminalColumn]
    split <;> simp [Λ.terminal_product_zero,mul_comm (residueOverN _)]
  apply Subtype.ext
  change (V₀).schrodingerOp P _ v.val = (V₀).finHeisenbergOp w ((V₀).projOn P v.val)
  rw [he,schrodingerOp_schrodingerAct_boxIndicator Λ.terminalApart,hw]
  simp [finHeisenbergOp,semichar,dotProduct,h0]

end Colmez.Terminal
