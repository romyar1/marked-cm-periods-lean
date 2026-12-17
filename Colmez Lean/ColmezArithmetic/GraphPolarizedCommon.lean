import ColmezArithmetic.GraphPolarizedLift
import ColmezArithmetic.ExtensionBaseDiagonal

/-!
# Polarization and all admissible diagonal maps over a common field

The polarization map pulls back along every further field extension.
The two lattices of admissible diagonal maps can therefore be treated
simultaneously with the chosen polarization.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] {e : Fin n → E →ₐ[ℚ] L}
    {Λ : Submodule ℤ (Fin n → ℂ)}


set_option maxHeartbeats 1450000 in
theorem PolarizedOver.baseChange (φ : L →+* T) (σ : T →+* ℂ)
    {U : CMExponential A e (σ.comp φ) Λ} {V : CMExponential B e (σ.comp φ) ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ)}
    (h : U.PolarizedOver V) : (U.baseChange φ σ).PolarizedOver (V.baseChange φ σ) := by
  let : Algebra L T := φ.toAlgebra
  let b := intBase L T
  let p : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A := (Over.mapPullbackAdj b).counit.app A
  let q : (Over.map b).obj ((Over.pullback b).obj B) ⟶ B := (Over.mapPullbackAdj b).counit.app B
  let R := (isGroupBaseChange_counit (O := 𝓞 E) (A := B) b).pushAddEquiv
    (complexBase_comp_intBase (K := L) σ)
  obtain ⟨rep,hr,f,hf,hg⟩ := h
  let g := (Over.pullback b).map f
  have he : g.left ≫ q.left = p.left ≫ f.left :=
    congrArg CommaMorphism.left ((Over.mapPullbackAdj b).counit.naturality f)
  refine ⟨rep,hr.baseChange φ σ,g,HodgeChart.extend_additive T f,fun z => R.injective ?_⟩
  apply Over.OverMorphism.ext
  change (((U.baseChange φ σ).u z).left ≫ g.left) ≫ q.left =
    ((V.baseChange φ σ).u (rep z)).left ≫ q.left
  have h₁ : ((U.baseChange φ σ).u z).left ≫ p.left = (U.u z).left :=
    U.baseChange_point φ σ z
  have h₂ : ((V.baseChange φ σ).u (rep z)).left ≫ q.left = (V.u (rep z)).left :=
    V.baseChange_point φ σ (rep z)
  rw [Category.assoc,he,← Category.assoc,h₁,h₂]
  exact congrArg CommaMorphism.left (hg z)

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 2100000 in
theorem polarized_extension {Δ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (U : ∀ σ, CMExponential A e σ (Δ σ))
    (V : ∀ σ, CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Δ σ)))
    (hd : 2 * n = Module.finrank ℚ E) (σ : L →+* ℂ) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (φ : L →+* F),
      F.val.toRingHom.comp φ = σ ∧
      let W := (U (F.val.toRingHom.comp φ)).baseChange φ F.val.toRingHom
      let Z := (V (F.val.toRingHom.comp φ)).baseChange φ F.val.toRingHom
      W.PolarizedOver Z ∧ W.ExtendDiagonal Z ∧ Z.ExtendDiagonal W := by
  have ha := projective_complex (fibre σ A)
  have hb := projective_complex (fibre σ B)
  have h := ((U σ).polarization_over (V σ)).and
    (((U σ).basis_over (V σ) hd ha hb).and ((V σ).basis_over (U σ) hd hb ha))
  obtain ⟨F,hF,φ,hφ,hp,h₁,h₂⟩ := h.with_embedding σ
  refine ⟨F,hF,φ,hφ,?_⟩
  rw [← hφ] at hp h₁ h₂
  exact ⟨hp.lift φ,BasisOver.extensions φ _ _ h₁,BasisOver.extensions φ _ _ h₂⟩

end Colmez.CMExponential
