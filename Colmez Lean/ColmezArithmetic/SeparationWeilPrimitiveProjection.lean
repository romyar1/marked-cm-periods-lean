import ColmezArithmetic.SeparationWeilProjectionBase
import ColmezArithmetic.SeparationWeilAxisExponential
import ColmezArithmetic.PrimitiveEigen
import ColmezArithmetic.CMModel

/-!
# A primitive eigenchart retaining the projection to the signed torus

The compositum with the prescribed splitting field gives the labelled
complex action. After principalization one has a primitive eigenchart
and the rigidified comparison with the very same complex variety.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField AlgebraicGeometry CategoryTheory CommRingCat
open scoped Classical
namespace Colmez.MarkedLine
open Vacuum
variable {E K L : Type} [Field E] [CMType E] [Field K] [NumberField K]
    [Field L] [NumberField L] {n : ℕ}
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {c : Pic Q.left} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {σ : L →+* ℂ} (D : MarkedLine E Q c A σ)

include D in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 2500000 in
theorem primitive_extension (sm : SmoothOfRelativeDimension n A.hom)
    (η : K →ₐ[ℚ] ℂ) (τ : Fin n → E →ₐ[ℚ] K) (hi : Function.Injective τ)
    (j : InfinitePlace E ≃ Fin n)
    (hj : ∀ w, η.comp (τ (j w)) = (Φ w).toRatAlgHom)
    (u : Uniformisation Q (TorusSpace E))
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (φ : K →ₐ[ℚ] T)
      (B : Over (Spec (of (𝓞 T)))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B),
      (∀ x : K, (φ x : ℂ) = η x) ∧ SmoothOfRelativeDimension n B.hom ∧
      Nonempty (MarkedLine E Q c B T.val.toRingHom) ∧
      Nonempty (PrimitiveEigen B (fun i => φ.comp (τ i))) := by
  obtain ⟨F,_,ψ,κ,hψ,hκ⟩ := common_field η σ
  let := κ.toAlgebra
  let b := intBase L F
  let X := (Over.pullback b).obj A
  obtain ⟨R⟩ := D.extend κ F.val.toRingHom hκ
  let d := fun i => ψ.comp (τ i)
  have ha (w : InfinitePlace E) (a : 𝓞 E) : F.val.toRingHom (d (j w) a) = Φ w a :=
    (hψ _).trans (AlgHom.congr_fun (hj w) a)
  obtain ⟨U,_⟩ := CMExponential.of_places R.cartesian u act j ha
  have hx : SmoothOfRelativeDimension n X.hom := MorphismProperty.of_isPullback
    (isGroupBaseChange_counit (O := 𝓞 E) (A := A) b).isPullback sm
  obtain ⟨T,_,inc,large⟩ :=
    primitive_eigenchart hx (label_comp_injective hi ψ) U.complexType
  let θ := IntermediateField.inclusion inc
  let := θ.toAlgebra
  let v := intBase F T
  let B := (Over.pullback v).obj X
  have h := isGroupBaseChange_counit (O := 𝓞 E) (A := X) v
  exact ⟨T,inferInstance,θ.comp ψ,B,inferInstance,inferInstance,hψ,
    MorphismProperty.of_isPullback h.isPullback hx,R.extend θ T.val.toRingHom (fun _ => rfl),
    large T le_rfl _ _ h⟩

end Colmez.MarkedLine
