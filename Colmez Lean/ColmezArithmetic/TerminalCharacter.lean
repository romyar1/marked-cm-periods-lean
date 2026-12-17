import Lib.ClassField.HeckeCharacter.TameModulus
import ColmezArithmetic.TerminalEmbedding
import Lib.ClassField.HeckeCharacter.AlgebraicValues

/-!
# The rank twist of a terminal determinant character

This adapts lines 137–138, 158–171 and 384–411 of Axiom Math,
New/UpperBound/Objects/Columns.lean, revision c578e9b1, Apache 2.0.
The character is monotone in p-adic norm as the rank increases,
independently of the matrix dimension.
-/
noncomputable section
open New Matrix GeneralLinearGroup Exchange Gf Space Seesaw Finset Real NumberField
namespace New.IsSplitLevel
variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ}
    [Fact N.Prime] [h : IsSplitLevel P N]

omit [Fact N.Prime] in
@[simp] lemma atPlaces_terminalEmbed (g : GL n (LocProd P)) : atPlaces P (terminalEmbed g) = g := by
  ext i j w : 3
  have h_at : (terminalEmbed g).atPlace w = GeneralLinearGroup.map (Pi.evalRingHom _ w) g :=
    atPlace_ofSplitPlaces star_notMem _ w
  exact congrArg (fun k : GL n (LocField w.1) ↦ k i j) h_at

open scoped Classical in
lemma atPlace_terminalEmbed_diagN (w : P) : (terminalEmbed (h.diagN n S)).atPlace w =
    diagGL fun i : n ⊕ Unit ↦
      if i.isLeft then 1 else if ↑w ∈ S then .mk0 (N : LocField w.1) NeZero.out else 1 :=
  (atPlace_ofSplitPlaces star_notMem _ w).trans (by simp [diagN, Units.ext_iff])

def edgeChar (χ : HeckeChar E) (k : ℕ) : GL n (LocProd P) →* ℂˣ :=
  (localChar P χ (-k)).toUnitHom.comp det

set_option maxHeartbeats 650000 in
lemma norm_edgeChar_diagN_anti {ι : ℂ →+* PadicAlgCl N} {χ : HeckeChar E}
    {k k' : ℕ} (hk : k ≤ k') :
    ‖ι (edgeChar χ k' (h.diagN n S))‖ ≤ ‖ι (edgeChar χ k (h.diagN n' S))‖ := by
  classical
  -- The local determinant `d w` is `N` or `1`, of norm `N⁻¹` or `1`; the square root of this norm
  -- has `N`-adic size at least `1`, and it occurs with the exponent `-k`.
  let d (w : P) : (LocField w.1)ˣ := if ↑w ∈ S then .mk0 N NeZero.out else 1
  have hd_one_le (w : P) : 1 ≤ ‖ι √‖(d w).1‖‖ := by
    rw [← one_le_sq_iff₀ (by simp), ← norm_pow, ← map_pow]
    norm_cast
    by_cases hw : ↑w ∈ S
    · simp [d, hw, norm_locField_eq_q_zpow, h.q_eq, h.v_natCast, norm_p_eq_inv, NeZero.one_le,
        NeZero.ne]
    · simp [d, hw]
  -- In every rank the value is a product over `P` of local factors at the determinants `d w`.
  have h_norm {r : Type} [Fintype r] [DecidableEq r] (l : ℕ) :
      ‖ι (edgeChar χ l (h.diagN r S))‖ = ∏ w : P,
        ‖ι (χ.finPart (locIdele w.1 (d w)) : ℂ)‖ * (‖ι √‖(d w).1‖‖ ^ l)⁻¹ := by
    have h_det : (edgeChar χ l (h.diagN r S) : ℂ) =
        localChar P χ (-l) (MulEquiv.piUnits.symm d : (LocProd P)ˣ) := by
      simp [diagN, edgeChar, d]
    have h_component (w : P) : Units.map (Pi.evalMonoidHom (fun v : P ↦ LocField v.1) w)
        (MulEquiv.piUnits.symm d) = d w := rfl
    simp [h_det, localChar, h_component]
  rw [h_norm, h_norm]
  gcongr with w
  · simp
  · exact hd_one_le w

end New.IsSplitLevel
