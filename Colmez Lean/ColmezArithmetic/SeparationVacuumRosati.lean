import ColmezArithmetic.SeparationVacuumEndomorphism

/-!
# The Picard identity from Rosati symmetry

For an integral similitude a of norm b², adjunction gives equality
of the polarizations of the two pullbacks. The common factor [2]
makes the resulting equality one of Picard classes. There is no
cancellation of a factor of two in the Picard group.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {k : Type} [Field k] {A : Over (Spec (of k))} [IsAbelianScheme A]
    {c : Pic A.left}

theorem diagonal_pairing (hc : c.ParallelogramLaw) (x : A ⟶ A) :
    c.pairing x x = 2 • c.atPoint x := by
  have h : c.atPoint (x + x) = 4 • c.atPoint x := by
    simpa [← two_smul ℕ (c.atPoint x),smul_smul] using hc x x
  rw [Pic.pairing,h,atPoint_zero]
  module

variable {E : Type} [Field E] [CMType E] [ModuleObj (𝓞 E) A]

theorem rosati_pull (a : Similitude E) (hc : c.ParallelogramLaw)
    (hr : ∀ x y : A ⟶ A, c.pairing (a.a • x) y = c.pairing x (star a.a • y)) :
    (c.pull ((2 : ℕ) • 𝟙 A).left).pull (a.a • 𝟙 A).left =
      c.pull ((2 * a.b) • 𝟙 A).left := by
  have he : star a.a * a.a = ((a.b ^ 2 : ℕ) : 𝓞 E) := by
    apply RingOfIntegers.ext
    rw [mul_comm]
    simpa [coe_star_ringOfIntegers] using a.norm
  have hp := hr (𝟙 A) (a.a • 𝟙 A)
  rw [← mul_smul,he,Nat.cast_smul_eq_nsmul,pairing_comm (𝟙 A),hc.pairing_nsmul_left,
    diagonal_pairing hc,diagonal_pairing hc] at hp
  have hid : c.atPoint (𝟙 A) = c := by simp [Pic.atPoint]
  rw [hid] at hp
  rw [pull_nsmul_eq_sq_smul hc,pull_nsmul_eq_sq_smul hc,map_nsmul]
  change (2 : ℕ)^2 • c.atPoint (a.a • 𝟙 A) = _
  linear_combination (norm := module) 2 • hp

end Colmez.Vacuum
