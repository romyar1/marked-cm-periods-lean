import ColmezArithmetic.SeparationWeilPrimitive
import ColmezArithmetic.SeparationIntegralFrame

/-!
# A chart independent of the candidate theta line

The trivial line has the constant section as its unique normalized
basis. It supplies a chart on the torus before any assertion about
the dimension of the algebraic theta sections is made.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.SectionLine
variable {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))}
    [IsAbelianScheme A] {σ : L →+* ℂ} {n : ℕ}
    {E : Type} [Field E] [CMType E] [ModuleObj (𝓞 E) A]
    {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A d σ Λ)

local notation "O" => (LineBundle.one (X := A.left))

def constantOne (A : Over (Spec (of (𝓞 L)))) : (LineBundle.one (X := A.left)).H0 (𝓞 L) :=
  ⟨fun _ => 1,⟨fun _ _ _ f _ _ => (map_one f.hom).symm,fun _ _ _ _ _ _ => (one_mul _).symm⟩,
    fun _ _ _ h => False.elim (h landsIn_top)⟩

omit [NumberField L] in
theorem primitive_one : Primitive (constantOne A) := by
  intro P hP
  let f := ofHom (Ideal.Quotient.mk P)
  let p := (0 : Over.mk (Spec.map f) ⟶ A).left
  refine ⟨_,p,(),?_,one_ne_zero⟩
  intro r hr
  have hp : p ≫ A.hom = Spec.map f := Over.w (0 : Over.mk (Spec.map f) ⟶ A)
  rw [hp,Spec.preimage_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr

include U in
theorem constant (t : (O).H0 (𝓞 L)) : ∃ c, Proportional σ (constantOne A) t c := by
  let g (z : Fin n → ℂ) := t.val () (of ℂ) (U.u z).left
  have hg : Differentiable ℂ g := fun z =>
    (U.hol z (t.property.1.1 ()) landsIn_top).2.differentiableAt
  let _ := U.lattice
  have hc : IsCompact (Set.range g) := by
    refine IsZLattice.isCompact_range_of_periodic Λ g hg.continuous ?_
    intro z l hl
    unfold g
    rw [map_add,(U.ker _).mpr hl,add_zero]
  refine ⟨g 0,fun p i _ => ?_⟩
  obtain ⟨z,rfl⟩ := U.surj p
  cases i
  change g z = g 0 * 1
  rw [mul_one]
  exact hg.apply_eq_apply_of_bounded hc.isBounded z 0

def trivial : IntegralSection A :=
  IntegralSection.ofBasis O (primitive_one.basis (constant U)).choose

end Colmez.Vacuum.SectionLine
