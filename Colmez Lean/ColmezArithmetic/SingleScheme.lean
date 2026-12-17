import ColmezArithmetic.SingleUniform
import ColmezArithmetic.RetractCarrier
import ColmezArithmetic.RetractDescent

/-!
# The height of a CM type presented by a single scheme

The input is a smooth abelian scheme with integral CM action and the
specified generic Lie characters. We require projectivity with a
symmetric system on one complex fibre. There is no chosen polarization,
dual abelian scheme, isogeny, or system of period lattices in the definition.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L]
    {n : ℕ} {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ}

def AtType (e : Fin n → E →ₐ[ℚ] L) (h : ℝ) : Prop :=
  ∃ (X : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 E) X)
    (W : X.left.Opens) (z : Fin n → Γ(X.left,W)) (σ : L →+* ℂ),
    SmoothOfRelativeDimension n X.hom ∧
    IsLieChart X (genericBase L) W z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a) ∧
    CMExponential.Projective (fibre σ X) ∧ h = faltingsHeight X

def SchemeHeight (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E) (h : ℝ) : Prop :=
  ∃ (_ : E →ₐ[ℚ] K) (L : Type) (_ : Field L) (_ : NumberField L) (ψ : K →ₐ[ℚ] L),
    AtType (fun i => ψ.comp (typeLabel η S i)) h

variable {h : ℝ}

set_option maxHeartbeats 1350000 in
theorem DualHeight.scheme {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    (hh : DualHeight η S h) : SchemeHeight η S h := by
  obtain ⟨ρ,T,_,_,ψ,σ,Δ,X,_,_,⟨U⟩,hX,_,rfl⟩ := hh
  obtain ⟨W,z,hz⟩ := diagonal_chart U.dimension
    (label_comp_injective (typeLabel_injective η S) ψ) U.complexType
  exact ⟨ρ,T,_,_,ψ,X,_,_,W,z,σ,U.dimension,hz,hX,rfl⟩

def UniformHeight (e : Fin n → E →ₐ[ℚ] L) (h : ℝ) : Prop :=
  ∃ (X : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 E) X)
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)),
    (∀ σ, Nonempty (CMExponential X e σ (Λ σ))) ∧
    (∀ σ, CMExponential.Projective (fibre σ X)) ∧ h = faltingsHeight X

set_option maxHeartbeats 1300000 in
theorem AtType.uniform (hh : AtType e h) : UniformHeight e h := by
  obtain ⟨X,_,_,W,z,σ,sm,hz,hX,rfl⟩ := hh
  choose Λ hu using CMExponential.uniform_of_chart (e := e) hz sm hX
  exact ⟨X,_,_,Λ,hu,hX.change_place,rfl⟩

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2600000 in
theorem UniformHeight.extend (hh : UniformHeight e h)
    {F : IntermediateField ℚ ℂ} [NumberField F] (φ : L →ₐ[ℚ] F) :
    UniformHeight (fun i => φ.comp (e i)) h := by
  obtain ⟨X,_,_,Λ,hU,hX,rfl⟩ := hh
  let U := fun σ => (hU σ).some
  let := φ.toAlgebra
  let f := φ.toRingHom
  let σ := F.val.toRingHom
  have hp := CMExponential.projective_over f (hX (σ.comp f))
  refine ⟨(Over.pullback (intBase L F)).obj X,_,_,fun τ => Λ (τ.comp f),
    fun τ => ⟨(U (τ.comp f)).baseChange f τ⟩,fun τ => hp.change_place τ,?_⟩
  exact (CMExponential.height_pullback U (U (σ.comp f)).dimension (T := F)).symm

end Colmez
