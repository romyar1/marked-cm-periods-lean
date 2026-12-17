import ColmezArithmetic.BostProjective
import Lib.Shimura.AbelianScheme.GlobalGoodReduction

/-!
# Projectivity on the canonical complex fibre of a descended group
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat

set_option maxHeartbeats 800000 in
theorem projective_of_groupBaseChange
    {S : Scheme.{0}} {R : Type} [Ring R]
    {A : Over S} [IsAbelianScheme A] [ModuleObj R A]
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj R Q]
    {b : Spec (of ℂ) ⟶ S} {p : (Over.map b).obj Q ⟶ A}
    (h : IsGroupBaseChange (R := R) b p) (hp : CMExponential.Projective Q) :
    CMExponential.Projective ((Over.pullback b).obj A) := by
  let bc := isGroupBaseChange_counit (A := A) (O := R) b
  have : IsLinear (R := R) (Iso.refl A).hom := by
    change IsLinear (R := R) (𝟙 A)
    exact ⟨fun _ ↦ by simp⟩
  obtain ⟨i, hi, _⟩ := bc.exists_linearIso h (Iso.refl A)
  let := hi.toIsAddMonHom
  exact projective_of_iso i hp

end Colmez.Vacuum
