import ColmezArithmetic.DiagonalChart
import ColmezArithmetic.PrimitiveChart

/-!
# Simultaneous diagonalization and normalization of the coordinate axes

The complex action is specified at one embedding. After a finite
extension, the primitive diagonal coordinates exist over every further
field of definition and on every compatible base change of the scheme.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}

structure PrimitiveEigen (A : Over (Spec (of (𝓞 L)))) [AddObj A] [ModuleObj (𝓞 E) A]
    (e : Fin n → E →ₐ[ℚ] L) where
  V : A.left.Opens
  z : Fin n → Γ(A.left, V)
  chart : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a)
  primitive : ∀ (i : Fin n) (c : L), Pi.single i c ∈ lieLattice A z ↔
    c ∈ (algebraMap (𝓞 L) L).range

variable {W : Type} [Field W] [CharZero W] [IsAlgClosed W]
    {K : IntermediateField ℚ W} [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj (𝓞 E) A]

set_option maxHeartbeats 1200000 in
theorem primitive_eigenchart (hd : SmoothOfRelativeDimension n A.hom)
    {e : Fin n → E →ₐ[ℚ] K} (hi : Function.Injective e) (h : ComplexType A e) :
    ∃ (F : IntermediateField ℚ W) (_ : NumberField F) (hK : K ≤ F),
      ∀ (T : IntermediateField ℚ W) [NumberField T] (hT : F ≤ T),
        letI := (IntermediateField.inclusion (hK.trans hT)).toAlgebra
        ∀ (B : Over (Spec (of (𝓞 T)))) [AddObj B] [ModuleObj (𝓞 E) B]
          (p : (Over.map (intBase K T)).obj B ⟶ A), IsGroupBaseChange (intBase K T) p →
          Nonempty (PrimitiveEigen B (fun i => (IntermediateField.inclusion (hK.trans hT)).comp (e i))) := by
  obtain ⟨V,z,hz⟩ := diagonal_chart hd hi h
  obtain ⟨F,hF,hK,hlarge⟩ := Principalize.exists_primitive_chart hd hz
  refine ⟨F,hF,hK,fun T _ hT => ?_⟩
  let := (IntermediateField.inclusion (hK.trans hT)).toAlgebra
  intro B _ _ p hb
  obtain ⟨β,U,hU,u,_,_,_,_,_,hchart,_,hprim⟩ := hlarge T hT B p hb
  refine ⟨⟨U,scaleChart hU u (pullChart p z),hchart _ ?_,?_⟩⟩
  · intro a
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact mul_comm _ _
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero, zero_mul, mul_zero]
  · intro i c
    have hs : c • (Pi.single i 1 : Fin n → T) = Pi.single i c := by
      ext j
      by_cases hj : j = i
      · subst j
        simp
      simp [Pi.single_eq_of_ne hj]
    rw [← hs,hprim]
    exact ⟨fun hc => ⟨⟨c,hc⟩,rfl⟩,by rintro ⟨d,rfl⟩; exact d.prop⟩

end Colmez
