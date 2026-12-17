import ColmezArithmetic.ExtensionBaseRealized
import ColmezArithmetic.StageBaseFactor

/-!
# Diagonal extensions persist after enlarging the number field

The pullback of each integral map acts by the same matrix on lifted
complex points, so the property holds for all integral diagonal maps.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.CMExponential
variable {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] {e : Fin n → E →ₐ[ℚ] L}
    {Λ Λ' : Submodule ℤ (Fin n → ℂ)} (φ : L →+* T) (σ : T →+* ℂ)
    (U : CMExponential A e (σ.comp φ) Λ) (V : CMExponential B e (σ.comp φ) Λ')

set_option maxHeartbeats 1300000 in
theorem baseChange_diagonal (h : U.ExtendDiagonal V) :
    (U.baseChange φ σ).ExtendDiagonal (V.baseChange φ σ) := by
  let : Algebra L T := φ.toAlgebra
  let b := intBase L T
  let p : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A := (Over.mapPullbackAdj b).counit.app A
  let q : (Over.map b).obj ((Over.pullback b).obj B) ⟶ B := (Over.mapPullbackAdj b).counit.app B
  let R := (isGroupBaseChange_counit (O := 𝓞 E) (A := B) b).pushAddEquiv
    (complexBase_comp_intBase (K := L) σ)
  intro d hd
  obtain ⟨f,hf,hg⟩ := h d hd
  let g := (Over.pullback b).map f
  have he : g.left ≫ q.left = p.left ≫ f.left :=
    congrArg CommaMorphism.left ((Over.mapPullbackAdj b).counit.naturality f)
  refine ⟨g,HodgeChart.extend_additive T f,fun z => R.injective ?_⟩
  ext
  change (((U.baseChange φ σ).u z).left ≫ g.left) ≫ q.left =
    ((V.baseChange φ σ).u (d * z)).left ≫ q.left
  rw [Category.assoc,he,← Category.assoc]
  have h₁ : ((U.baseChange φ σ).u z).left ≫ p.left = (U.u z).left :=
    U.baseChange_point φ σ z
  have h₂ : ((V.baseChange φ σ).u (d * z)).left ≫ q.left = (V.u (d * z)).left :=
    V.baseChange_point φ σ (d * z)
  rw [h₁,h₂]
  exact congrArg CommaMorphism.left (hg z)

end Colmez.CMExponential
