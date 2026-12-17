import ColmezArithmetic.GraphBasis
import ColmezArithmetic.CanonicalProjective

/-!
# Integral homomorphisms from rectangular maps of CM lattices

Source and target may have different dimensions and unrelated CM
fields. A map preserving periods algebraizes over one finite extension
and over every larger field inside the complex numbers.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField SharedLean.CM
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n m : ℕ} {E E' L : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
    [Field L] [NumberField L] {σ : L →+* ℂ}
    {e : Fin n → E →ₐ[ℚ] L} {e' : Fin m → E' →ₐ[ℚ] L}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Λ' : Submodule ℤ (Fin m → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E') B]
    (U : CMExponential A e σ Λ) (V : CMExponential B e' σ Λ')
    (f : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))

def RectangularOver (F : IntermediateField ℚ ℂ) [NumberField F] : Prop :=
  ∀ φ : L →+* F, F.val.toRingHom.comp φ = σ →
    ∃ g : fibre σ A ⟶ fibre σ B, (∀ z, U.fibreMap z ≫ g = V.fibreMap (f z)) ∧
      Realizes (A := A) (B := B) (projection σ A) (projection σ B) g φ F.val.toRingHom

set_option maxHeartbeats 2000000 in
theorem rectangular_over (hf : ∀ z ∈ Λ, f z ∈ Λ') : OverFinite (U.RectangularOver V f) := by
  obtain ⟨I,hI,N,hn,hpn⟩ := projective_complex (fibre σ A)
  obtain ⟨J,hJ,M,hm,hpm⟩ := projective_complex (fibre σ B)
  have hmap : ∀ z ∈ U.uniform.lattice, f z ∈ V.uniform.lattice := hf
  obtain ⟨g,⟨hg,he⟩,_⟩ := ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap
    U.uniform V.uniform f hmap hn hpn hm hpm
  have hp := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  have hq := isGroupBaseChange_counit (O := 𝓞 E') (A := B) (complexBase σ)
  obtain ⟨F,hF,h⟩ := Colmez.Graph.integral (A := A) (B := B) U.uniform V.uniform
    (IsGroupBaseChange.forgetAction _ _ hp) (IsGroupBaseChange.forgetAction _ _ hq) g
  exact ⟨F,hF,fun K _ hl φ hφ => ⟨g,he,h K hl φ hφ⟩⟩

variable {F : IntermediateField ℚ ℂ} [NumberField F] (φ : L →+* F)
    {U' : CMExponential A e (F.val.toRingHom.comp φ) Λ}
    {V' : CMExponential B e' (F.val.toRingHom.comp φ) Λ'}
    {f : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)}

set_option maxHeartbeats 1700000 in
theorem RectangularOver.lift (h : U'.RectangularOver V' f F) :
    letI := φ.toAlgebra
    ∃ g : integralOver φ A ⟶ integralOver φ B, IsAdditive g ∧
      ∀ z, (U'.baseChange φ F.val.toRingHom).u z ≫ g =
        (V'.baseChange φ F.val.toRingHom).u (f z) := by
  let := φ.toAlgebra
  let τ := F.val.toRingHom
  obtain ⟨k,hk,g,a,hg,ha,he⟩ := h φ rfl
  refine ⟨g,hg,fun z => Over.OverMorphism.ext ?_⟩
  apply pullback.hom_ext
  · change (((U'.baseChange φ τ).u z).left ≫ g.left) ≫ pullback.fst B.hom (intBaseHom φ) =
      ((V'.baseChange φ τ).u (f z)).left ≫ pullback.fst B.hom (intBaseHom φ)
    have hu : (U'.fibreMap z).left ≫ k.left = (V'.fibreMap (f z)).left :=
      congrArg Over.Hom.left (hk z)
    refine (congrArg (fun w : Spec (of ℂ) ⟶ (integralOver φ A).left =>
      (w ≫ g.left) ≫ pullback.fst B.hom (intBaseHom φ)) (U'.fibre_lift φ τ ha z)).trans ?_
    refine Eq.trans ?_ (V'.baseChange_point φ τ (f z)).symm
    change (((U'.fibreMap z).left ≫ a.left) ≫ g.left) ≫ pullback.fst B.hom (intBaseHom φ) =
      (V'.u (f z)).left
    rw [Category.assoc,Category.assoc,he,← Category.assoc,hu,V'.fibre_left]
  · exact (Over.w _).trans (Over.w _).symm

end Colmez.CMExponential
