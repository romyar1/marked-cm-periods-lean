/-
The tensor ideal comparison and principal basis construction adapt Axiom Math
c578e9b1, New/Derivatives/Vacuum/PrincipalThetaBaseChange.lean, lines 14–64,
and ThetaPushforward.lean, lines 1002–1015, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilInvertible

/-!
# Principalization at a specified complex embedding

The field of definition of a model need not be a subfield of the
complex numbers. Realize it there by the specified embedding, principalize
the direct image ideal once, and pass the basis to the pulled line over
any further number field extension, including abstract coefficient fields.
-/
noncomputable section
open New NumberField CategoryTheory AlgebraicGeometry CommRingCat ERH.VacuumDescent
open scoped TensorProduct
namespace Colmez.Vacuum.SectionLine

private def tensorIdealEquivMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] (I : Ideal R) : A ⊗[R] I ≃ₗ[A] I.map (algebraMap R A) := by
  let e := TensorProduct.AlgebraTensorModule.rid R A A
  let p := (I : Submodule R R).baseChange A
  have he : p.map e.toLinearMap = I.map (algebraMap R A) := by
    rw [show p = _ from Submodule.baseChange_eq_span A I, Submodule.map_span]
    change Submodule.span A _ = Ideal.span _
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by simp [e, Algebra.smul_def]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨1 ⊗ₜ[R] r, ⟨r, hr, rfl⟩, by simp [e, Algebra.smul_def]⟩
  exact (Submodule.toBaseChange.toLinearEquiv A I).trans
    ((Submodule.equivMapOfInjective e.toLinearMap e.injective p).trans (.ofEq _ _ he))

variable {L : Type} [Field L] [NumberField L] {T : Type} [Field T] [NumberField T]

abbrev integers (φ : L →ₐ[ℚ] T) : 𝓞 L →+* 𝓞 T := RingOfIntegers.mapRingHom φ.toRingHom

theorem integers_injective (φ : L →ₐ[ℚ] T) : Function.Injective (integers φ) :=
  fun _ _ eq ↦ RingOfIntegers.ext (φ.injective (congrArg (fun z : 𝓞 T ↦ (z : T)) eq))

theorem principalize_embedding (σ : L →+* ℂ) (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (e : L →ₐ[ℚ] K),
      (∀ x : L, (e x : ℂ) = σ x) ∧
      ∀ (S : Type) [Field S] [NumberField S] (j : K →ₐ[ℚ] S),
        ∃ g : 𝓞 S, g ≠ 0 ∧
          I.map (integers (j.comp e)) = Ideal.span {g} := by
  let K₀ := σ.toRatAlgHom.fieldRange
  let e₀ : L →ₐ[ℚ] K₀ := σ.toRatAlgHom.equivFieldRange.toAlgHom
  have : FiniteDimensional ℚ K₀ :=
    FiniteDimensional.of_surjective e₀.toLinearMap σ.toRatAlgHom.equivFieldRange.surjective
  have : NumberField K₀ := {}
  have h₀ : I.map (integers e₀) ≠ ⊥ := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro h
    have hx' := Ideal.mem_map_of_mem (integers e₀) hx
    rw [h, Ideal.mem_bot] at hx'
    exact hne (integers_injective e₀ (hx'.trans (map_zero _).symm))
  obtain ⟨K,_,h,g,hg,hi⟩ := exists_intermediateField_principalizing_ideal K₀ _ h₀
  refine ⟨K,inferInstance,(IntermediateField.inclusion h).comp e₀,fun _ => rfl,?_⟩
  intro S _ _ j
  refine ⟨integers j g,(map_ne_zero_iff _ (integers_injective j)).mpr hg,?_⟩
  have hmap : I.map (integers (j.comp
      ((IntermediateField.inclusion h).comp e₀))) =
      ((I.map (integers e₀)).map (ringOfIntegersIncl h)).map (integers j) := by
    rw [Ideal.map_map, Ideal.map_map]
    rfl
  rw [hmap,hi,Ideal.map_span,Set.image_singleton]

variable {A : Over (Spec (of (𝓞 L)))} {I : Type} (M : LineBundle A.left I)

abbrev baseLine (φ : L →ₐ[ℚ] T) :=
  letI := (integers φ).toAlgebra
  ThetaPushforward.lineOver (S := 𝓞 T) A M

set_option maxHeartbeats 1000000 in
theorem principal_basis (σ : L →+* ℂ) [Module.Invertible (𝓞 L) (M.H0 (𝓞 L))] :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (e : L →ₐ[ℚ] K),
      (∀ x : L, (e x : ℂ) = σ x) ∧
      ∀ (S : Type) [Field S] [NumberField S] (j : K →ₐ[ℚ] S),
        Nonempty (Module.Basis Unit (𝓞 S)
          ((baseLine M (j.comp e)).H0 (𝓞 S))) := by
  obtain ⟨P, ⟨u⟩⟩ := Module.Invertible.exists_linearEquiv_ideal (𝓞 L) (M.H0 (𝓞 L))
  have hP : P ≠ ⊥ := by
    intro h
    have : Subsingleton P := h ▸ inferInstanceAs (Subsingleton (⊥ : Ideal (𝓞 L)))
    have : Subsingleton (M.H0 (𝓞 L)) := u.injective.subsingleton
    exact one_ne_zero (FaithfulSMul.eq_of_smul_eq_smul (α := M.H0 (𝓞 L))
      fun m ↦ Subsingleton.elim ((1 : 𝓞 L) • m) (0 • m))
  obtain ⟨K,_,e,he,h⟩ := principalize_embedding σ P hP
  refine ⟨K,inferInstance,e,he,?_⟩
  intro S _ _ j
  let φ := j.comp e
  let := (integers φ).toAlgebra
  have : Module.Finite (𝓞 L) (𝓞 S) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 S)
  have : Module.IsTorsionFree (𝓞 L) (𝓞 S) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (integers_injective φ)
  have : Module.FinitePresentation (𝓞 L) (𝓞 S) := Module.finitePresentation_of_finite (𝓞 L) (𝓞 S)
  have : Module.Projective (𝓞 L) (𝓞 S) := Module.Flat.projective_of_finitePresentation
  obtain ⟨g,hg,hJ⟩ := h S j
  let J := P.map (integers φ)
  change J = Ideal.span {g} at hJ
  have : J.IsPrincipal := ⟨_, hJ⟩
  have ne : J ≠ ⊥ := hJ ▸ Ideal.span_singleton_eq_bot.not.mpr hg
  let t : ((𝓞 S) ⊗[𝓞 L] (M.H0 (𝓞 L))) ≃ₗ[𝓞 S] J :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (𝓞 S) (𝓞 S)) u).trans
      (tensorIdealEquivMap P)
  let b := (Module.Basis.singleton Unit (𝓞 S)).map ((Ideal.isoBaseOfIsPrincipal ne).trans t.symm)
  exact ⟨b.map (ThetaPushforward.equivOfFiniteProjective A M)⟩
end Colmez.Vacuum.SectionLine
