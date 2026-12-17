import ColmezArithmetic.SeparationModelInversion

/-!
# The polarized CM action on any coefficient extension

The point equivalence of a linear base change preserves the pairing.
Hence the parallelogram law and the Rosati identity for all points
remain valid over any extension.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

namespace Change
variable {S S' : Scheme.{0}} {R : Type} [Ring R]
    {A : Over S} [AddObj A] [ModuleObj R A] {A' : Over S'} [AddObj A'] [ModuleObj R A']
    {b : S' ⟶ S} {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (R := R) b p)
    {c : Pic A.left} {T : Over S'}

lemma atPoint (x : T ⟶ A') :
    (show Pic A'.left from c.pull p.left).atPoint x = c.atPoint (h.pointEquiv x) := by
  rw [Pic.atPoint,Pic.atPoint,← Pic.pull_comp]
  rfl

include h in
theorem symmetric (hc : c.ParallelogramLaw) : (show Pic A'.left from c.pull p.left).ParallelogramLaw := by
  intro U x y
  have he := hc (h.pointEquiv x) (h.pointEquiv y)
  rw [← map_add,← map_sub,← h.pointEquiv.map_zero] at he
  simp only [atPoint h]
  exact he

lemma pairing (x y : T ⟶ A') :
    (show Pic A'.left from c.pull p.left).pairing x y =
      c.pairing (h.pointEquiv x) (h.pointEquiv y) := by
  rw [Pic.pairing,Pic.pairing,← map_add,← h.pointEquiv.map_zero]
  simp only [atPoint h]

include h in
theorem adjoint (a d : R) (hc : ∀ ⦃U : Over S⦄ (x y : U ⟶ A),
    c.pairing (a • x) y = c.pairing x (d • y)) (x y : T ⟶ A') :
    (show Pic A'.left from c.pull p.left).pairing (a • x) y =
      (show Pic A'.left from c.pull p.left).pairing x (d • y) := by
  rw [pairing h,pairing h,map_smul,map_smul]
  exact hc _ _

end Change
end Colmez.Vacuum
