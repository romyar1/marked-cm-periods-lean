import ColmezArithmetic.SeparationIntegralSquare

/-!
# Detecting the polarization on a specified Cartesian fibre

The comparison need only present the marked geometric fibre as a linear
base change. Its scheme need not be the chosen categorical pullback.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Change
variable {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    {O : Type} [Ring O] {A : Over (Spec (of R))} [IsAbelianScheme A] [ModuleObj O A]
    {Q : Over (Spec (of k))} [AddObj Q] [ModuleObj O Q]
    {j : R →+* k} (hj : Function.Injective j)
    {p : (Over.map (specMap j)).obj Q ⟶ A} (g : IsGroupBaseChange (R := O) _ p)

include hj g in
theorem symmetric_of_marked {c : Pic A.left} (h : (c.pull p.left).ParallelogramLaw (A := Q)) :
    c.ParallelogramLaw := by
  let d ⦃B : Over (Spec (of R))⦄ (v w : B ⟶ A) :=
    c.atPoint (v + w) + c.atPoint (v - w) + 2 • c.atPoint (0 : B ⟶ A) -
      2 • (c.atPoint v + c.atPoint w)
  intro T x y
  apply sub_eq_zero.mp
  refine square j hj d ?_ ?_ ?_ x y
  · intro B U v w f
    simp only [d,Pic.atPoint,map_sub,map_add,map_nsmul,← Pic.pull_comp,
      ← Over.comp_left,comp_add,AddGrpObj.comp_sub,comp_zero]
  · simp only [d,add_zero,two_smul,sub_self]
  · intro B v w
    have hs := h (g.pointEquiv.symm v) (g.pointEquiv.symm w)
    simp only [atPoint g,map_add,map_sub,map_zero,LinearEquiv.apply_symm_apply] at hs
    exact sub_eq_zero.mpr hs

include hj g in
theorem adjoint_of_marked {c : Pic A.left} (a b : O)
    (h : ∀ ⦃T : Over (Spec (of k))⦄ (v w : T ⟶ Q),
      (show Pic Q.left from c.pull p.left).pairing (a • v) w = (show Pic Q.left from c.pull p.left).pairing v (b • w))
    {T : Over (Spec (of R))} (x y : T ⟶ A) :
    c.pairing (a • x) y = c.pairing x (b • y) := by
  let d ⦃B : Over (Spec (of R))⦄ (v w : B ⟶ A) := c.pairing (a • v) w - c.pairing v (b • w)
  apply sub_eq_zero.mp
  refine square j hj d ?_ ?_ ?_ x y
  · intro B U v w f
    simp only [d,Pic.pairing,Pic.atPoint,map_sub,map_add,← Pic.pull_comp,
      ← Over.comp_left,comp_add,comp_zero,ModuleObj.comp_smul]
  · simp only [d,smul_zero,sub_self]
  · intro B v w
    have hs := h (g.pointEquiv.symm v) (g.pointEquiv.symm w)
    simp only [pairing g,map_smul,LinearEquiv.apply_symm_apply] at hs
    exact sub_eq_zero.mpr hs

end Colmez.Vacuum.Change
