import ColmezArithmetic.SeparationRefineMultiplier

/-!
# Cancellation of the cube and adjoint multipliers

The cross term of the Appell–Humbert multiplier is multiplicative in
each pair of variables and satisfies the same adjoint identity as the
Hermitian form.
-/
noncomputable section
open New New.RealComplexForm NumberField
open scoped Real
namespace Colmez.Vacuum.Refinement
open IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] {l m n : TorusSpace E} (x y z : TorusSpace E)

def crossTerm (l m x y : TorusSpace E) :=
  Complex.exp ((π : ℂ) * Complex.I * (fockForm _).riemannForm m l) *
    Complex.exp (fockForm _ l y + fockForm _ m x + (fockForm _ l m + fockForm _ m l) / 2)

theorem cross_add : crossTerm (l+m) n (x+y) z = crossTerm l n x z * crossTerm m n y z := by
  simp only [crossTerm,map_add,_root_.add_apply,Complex.ofReal_add,← Complex.exp_add]
  congr 1
  ring

theorem cross_adjoint (a : 𝓞 E) :
    crossTerm (diagonal a l) m (diagonal a x) y =
      crossTerm l (diagonal (star a) m) x (diagonal (star a) y) := by
  simp only [crossTerm,riemannForm_def,form_adjoint a,form_adjoint (star a),star_star]

variable [WeilData E]

theorem factor_sum (hl : l ∈ realLattice E Unit) (hm : m ∈ realLattice E Unit) :
    factor (l+m) (x+y) = factor l x * factor m y * crossTerm l m x y := by
  have he : fockForm _ (l+m) (x+y) + fockForm _ (l+m) (l+m) / 2 =
      (fockForm _ l x + fockForm _ l l / 2) + (fockForm _ m y + fockForm _ m m / 2) +
      (fockForm _ l y + fockForm _ m x + (fockForm _ l m + fockForm _ m l) / 2) := by
    simp only [map_add,_root_.add_apply]
    ring
  unfold factor crossTerm
  rw [signed_appell.semicharacter l hl m hm,he,Complex.exp_add,Complex.exp_add]
  ring

theorem factor_cube (hl : l ∈ realLattice E Unit) (hm : m ∈ realLattice E Unit)
    (hn : n ∈ realLattice E Unit) :
    factor (l+m) (x+y) * factor (l+n) (x+z) * factor (m+n) (y+z) =
      factor (l+m+n) (x+y+z) * factor l x * factor m y * factor n z := by
  rw [factor_sum _ _ (add_mem hl hm) hn,cross_add,factor_sum _ _ hl hm,
    factor_sum _ _ hl hn,factor_sum _ _ hm hn]
  ring

theorem factor_rosati (a : 𝓞 E) (hl : l ∈ realLattice E Unit) (hm : m ∈ realLattice E Unit) :
    factor (l + diagonal (star a) m) (x + diagonal (star a) y) *
      factor (diagonal a l) (diagonal a x) * factor m y =
    factor (diagonal a l + m) (diagonal a x + y) *
      factor l x * factor (diagonal (star a) m) (diagonal (star a) y) := by
  rw [factor_sum _ _ hl (diagonal_lattice (star a) hm),
    factor_sum _ _ (diagonal_lattice a hl) hm,cross_adjoint]
  ring

end Colmez.Vacuum.Refinement
