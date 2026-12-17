import ColmezArithmetic.GraphRealization
import ColmezArithmetic.GraphFibre
import ColmezArithmetic.ExtensionBaseExponential

/-!
# Recovering the prescribed diagonal action on the lifted periods

Two points over the given complex embedding agree as soon as they
agree after projection to the integral model over the smaller field.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] {e : Fin n → E →ₐ[ℚ] L}
    {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (φ : L →+* T) (σ : T →+* ℂ)
    (U : CMExponential A e (σ.comp φ) Λ) (V : CMExponential B e (σ.comp φ) Λ')

set_option maxHeartbeats 1000000 in
theorem fibre_lift {a : (Over.map (complexBase σ)).obj (fibre (σ.comp φ) A) ⟶ integralOver φ A}
    (ha : a.left ≫ pullback.fst A.hom (intBaseHom φ) = (projection (σ.comp φ) A).left)
    (z : Fin n → ℂ) :
    letI := φ.toAlgebra
    ((U.baseChange φ σ).u z).left = (U.fibreMap z).left ≫ a.left := by
  let := φ.toAlgebra
  apply pullback.hom_ext
  · change ((U.baseChange φ σ).u z).left ≫ pullback.fst A.hom (intBaseHom φ) =
      ((U.fibreMap z).left ≫ a.left) ≫ pullback.fst A.hom (intBaseHom φ)
    rw [Category.assoc,ha,U.fibre_left]
    exact U.baseChange_point φ σ z
  · change ((U.baseChange φ σ).u z).left ≫ (integralOver φ A).hom =
      ((U.fibreMap z).left ≫ a.left) ≫ (integralOver φ A).hom
    rw [Category.assoc,Over.w a]
    change _ = (U.fibreMap z).left ≫ (fibre (σ.comp φ) A).hom ≫ complexBase σ
    rw [← Category.assoc,Over.w]
    exact (Over.w _).trans (Category.id_comp _).symm

set_option maxHeartbeats 1400000 in
theorem extends_of_realization (d : diagonalMaps Λ Λ')
    {f : fibre (σ.comp φ) A ⟶ fibre (σ.comp φ) B}
    (hf : ∀ z, U.fibreMap z ≫ f = V.fibreMap (d.val * z))
    (hr : Realizes (A := A) (B := B) (projection (σ.comp φ) A) (projection (σ.comp φ) B) f φ σ) :
    letI := φ.toAlgebra
    (U.baseChange φ σ).ExtendsAt (V.baseChange φ σ) d := by
  let := φ.toAlgebra
  obtain ⟨g,a,hg,ha,he⟩ := hr
  refine ⟨g,hg,fun z => Over.OverMorphism.ext ?_⟩
  apply pullback.hom_ext
  · change (((U.baseChange φ σ).u z).left ≫ g.left) ≫ pullback.fst B.hom (intBaseHom φ) =
      ((V.baseChange φ σ).u (d.val * z)).left ≫ pullback.fst B.hom (intBaseHom φ)
    have hu : (U.fibreMap z).left ≫ f.left = (V.fibreMap (d.val * z)).left :=
      congrArg Over.Hom.left (hf z)
    refine (congrArg (fun w : Spec (of ℂ) ⟶ (integralOver φ A).left =>
      (w ≫ g.left) ≫ pullback.fst B.hom (intBaseHom φ)) (U.fibre_lift φ σ ha z)).trans ?_
    refine Eq.trans ?_ (V.baseChange_point φ σ (d.val * z)).symm
    change (((U.fibreMap z).left ≫ a.left) ≫ g.left) ≫ pullback.fst B.hom (intBaseHom φ) =
      (V.u (d.val * z)).left
    rw [Category.assoc,Category.assoc,he,← Category.assoc,hu,V.fibre_left]
  · exact (Over.w _).trans (Over.w _).symm

end Colmez.CMExponential
