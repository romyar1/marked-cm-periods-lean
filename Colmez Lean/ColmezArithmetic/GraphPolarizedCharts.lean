import ColmezArithmetic.GraphPolarizedCommon
import ColmezArithmetic.RetractCarrier
import SharedLean.CM.CommonEmbeddings

/-!
# Simultaneously prepared Lie charts above the specified embedding

Choose the embedding above the mark before descending the polarization
and the integral diagonal maps. Normalize both Lie charts over a larger
field. These extensions preserve the height of the original model.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {n : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]

structure PolarizedCharts (e : Fin n → E →ₐ[ℚ] F) where
  A : Over (Spec (of (𝓞 F)))
  B : Over (Spec (of (𝓞 F)))
  [abelian : IsAbelianScheme A]
  [abelian' : IsAbelianScheme B]
  [action : ModuleObj (𝓞 E) A]
  [action' : ModuleObj (𝓞 E) B]
  C : PrimitiveEigen A e
  D : PrimitiveEigen B e
  Λ : (F →+* ℂ) → Submodule ℤ (Fin n → ℂ)
  U : ∀ σ, CMExponential A e σ (Λ σ)
  V : ∀ σ, CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ))
  pol : (U F.val.toRingHom).PolarizedOver (V F.val.toRingHom)
  forward : (U F.val.toRingHom).ExtendDiagonal (V F.val.toRingHom)
  backward : (V F.val.toRingHom).ExtendDiagonal (U F.val.toRingHom)

attribute [local instance] PolarizedCharts.abelian PolarizedCharts.abelian'
  PolarizedCharts.action PolarizedCharts.action'

variable {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {h : ℝ}

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2900000 in
theorem CMExponential.polarized_charts {A B : Over (Spec (of (𝓞 F)))}
    [IsAbelianScheme A] [IsAbelianScheme B] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E) (ψ : K →ₐ[ℚ] F)
    (hψ : ∀ x, F.val (ψ x) = η x)
    (Δ : (F →+* ℂ) → Submodule ℤ (Fin (typeDimension η S) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η S i)) σ (Δ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η S i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Δ σ)))
    (hp : (U F.val.toRingHom).PolarizedOver (V F.val.toRingHom))
    (hf : (U F.val.toRingHom).ExtendDiagonal (V F.val.toRingHom))
    (hb : (V F.val.toRingHom).ExtendDiagonal (U F.val.toRingHom)) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (ξ : K →ₐ[ℚ] T)
      (P : PolarizedCharts (fun i => ξ.comp (typeLabel η S i))),
      (∀ x, T.val (ξ x) = η x) ∧ faltingsHeight A = faltingsHeight P.A := by
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  have hA := (U F.val.toRingHom).dimension
  have hB := (V F.val.toRingHom).dimension
  obtain ⟨T,hT,hFT,⟨C⟩,⟨D⟩⟩ :=
    CMExponential.charts (U F.val.toRingHom) (V F.val.toRingHom) hA hB hi
  let φ := IntermediateField.inclusion hFT
  let := φ.toAlgebra
  let b := intBase F T
  let f := φ.toRingHom
  let σ := T.val.toRingHom
  refine ⟨T,hT,φ.comp ψ,
    { A := (Over.pullback b).obj A, B := (Over.pullback b).obj B
      C := C, D := D, Λ := fun τ => Δ (τ.comp f)
      U := fun τ => (U (τ.comp f)).baseChange f τ
      V := fun τ => (V (τ.comp f)).baseChange f τ
      pol := hp.baseChange f σ
      forward := CMExponential.baseChange_diagonal f σ _ _ hf
      backward := CMExponential.baseChange_diagonal f σ _ _ hb },hψ,?_⟩
  exact (CMExponential.height_pullback U hA (T := T)).symm

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3000000 in
theorem DualHeight.polarized_charts [IsCMField E] [IsGalois ℚ K] (hh : DualHeight η S h) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (ξ : K →ₐ[ℚ] T)
      (P : PolarizedCharts (fun i => ξ.comp (typeLabel η S i))),
      (∀ x, T.val (ξ x) = η x) ∧ h = faltingsHeight P.A := by
  obtain ⟨ρ,L,hL,hN,ψ,σ,Δ,A,hA,a,⟨U⟩,pA,⟨B,hB,b,⟨V⟩,pB⟩,rfl⟩ := hh
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  choose Γ₀ h₁ h₂ using U.conjugate_pair V hi U.dimension V.dimension pA pB
  let X := fun τ => (h₁ τ).some
  let Y := fun τ => (h₂ τ).some
  obtain ⟨τ,hτ⟩ := extend_mark η ψ
  obtain ⟨G,hG,φ,hφ,hp,hf,hb⟩ :=
    CMExponential.polarized_extension X Y (typeDimension_eq η S ρ) τ.toRingHom
  let := φ.toAlgebra
  let b₀ := intBase L G
  have hm (x) : G.val ((φ.toRatAlgHom.comp ψ) x) = η x :=
    (DFunLike.congr_fun hφ (ψ x)).trans (AlgHom.congr_fun hτ x)
  rw [← CMExponential.height_pullback X U.dimension (T := G)]
  exact CMExponential.polarized_charts
    (A := (Over.pullback b₀).obj A) (B := (Over.pullback b₀).obj B) η S
    (φ.toRatAlgHom.comp ψ) hm (fun ν => Γ₀ (ν.comp φ))
    (fun ν => (X (ν.comp φ)).baseChange φ ν)
    (fun ν => (Y (ν.comp φ)).baseChange φ ν) hp hf hb

end Colmez
