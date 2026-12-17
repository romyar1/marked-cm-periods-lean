import ColmezArithmetic.TerminalIntegralAbove
import ColmezArithmetic.TerminalUp

/-!
# The local operator carries the marked ball into its dual

The right translations are computed on global forms in arbitrary
coordinates. The argument adapts Axiom Math,
New/UpperBound/Divisibility/ColengthAtLevel.lean, lines 223–245, and
New/Derivatives/Vacuum/TightFrames.lean, lines 2103–2107, revision
c578e9b1 (Apache 2.0).
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf New.stdLattice New.WeilData
open SemilocalField Matrix NumberField
open scoped Classical
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {P : Finset (FinPlace E)}
    {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N] (i : n ⊕ Unit ≃ R)
    (S : Finset (FinPlace E)) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

def residueShift (y : n ⊕ Unit → P → ZMod N) : Gf E R :=
  dualBasis (P := P) i S * Λ.terminalEmbed (reindexGL i (inclGL (Λ.lastRowColGL y))) *
    (basis (P := P) i S)⁻¹

set_option maxHeartbeats 750000 in
theorem up_value (φ : AlgForm R κ e) (x : Gf E R) :
    (upOperator (formRep i (basis (P := P) i S) κ e P) φ).val x =
      ∑ y : n ⊕ Unit → P → ZMod N with IsUnit (y (.inr ())),
        psiN (y (.inr ())) • φ.val (x * residueShift i S y) := by
  simp [upOperator,formRep,localPoint,residueShift,dualBasis,mul_assoc]

variable [PadicPlace N]

omit Λ in
theorem psi_norm (y : P → ZMod N) : ‖ιₚ (psiN y)‖ = 1 :=
  (ιₚ.toMonoidHom.isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one

set_option maxHeartbeats 850000 in
theorem up_gauge {φ : AlgForm R κ e} (hφ : GaugeLe (basis (P := P) i S) 1 φ) :
    GaugeLe (dualBasis (P := P) i S) 1
      (upOperator (formRep i (basis (P := P) i S) κ e P) φ) := by
  intro x
  rw [up_value]
  refine weylGauge_sum_le _ zero_le_one fun y _ => ?_
  rw [weylGauge_smul,psi_norm,one_mul,
    ← weylGauge_mul_of_mem_integralAbove _ (embed_integral (P := P) i (Λ.lastRowColGL y))]
  have he : x * dualBasis (P := P) i S *
      Λ.terminalEmbed (reindexGL i (inclGL (Λ.lastRowColGL y))) =
      x * residueShift i S y * basis (P := P) i S := by simp [residueShift,mul_assoc]
  rw [he]
  exact hφ _

end Colmez.Terminal
