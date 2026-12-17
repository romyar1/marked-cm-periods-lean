import ColmezArithmetic.UniformPair
import ColmezArithmetic.IntegralIsogeny
import ColmezArithmetic.DeRhamLine
import ColmezArithmetic.EigenModel

/-!
# A geometric presentation of a CM height

Start with two abelian schemes, an integral CM-linear isogeny,
primitive eigenvectors, dual complex uniformizations and saturated
Hodge inclusions in invertible de Rham lines. This supplies all the
chart-dependent isogeny data and all the Betti and Lie lattice inputs.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field K] [NumberField K] {n : ℕ}

theorem PrimitiveEigen.stable {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} (C : PrimitiveEigen A e) :
    StableLie e (lieLattice A C.z) := by
  intro a v hv
  have ht := HasTangentMatrix.mulVec_mem_lieLattice C.chart C.chart
    (HasTangentMatrix.smul_id C.chart a) hv
  exact (show (Matrix.diagonal (fun i => e i a)).mulVec v = (fun i => e i a * v i)
    from funext fun i => Matrix.mulVec_diagonal _ _ _) ▸ ht

structure PresentedPair (e : Fin n → E →ₐ[ℚ] L) where
  A : Over (Spec (of (𝓞 L)))
  B : Over (Spec (of (𝓞 L)))
  [abelian : IsAbelianScheme A]
  [abelian' : IsAbelianScheme B]
  [action : ModuleObj (𝓞 E) A]
  [action' : ModuleObj (𝓞 E) B]
  sm : SmoothOfRelativeDimension n A.hom
  sm' : SmoothOfRelativeDimension n B.hom
  C : PrimitiveEigen A e
  D : PrimitiveEigen B e
  Λ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)
  U : ∀ σ, CMExponential A e σ (Λ σ)
  U' : ∀ σ, CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing (Fin n)).dualSubmodule (Λ σ))
  isogeny : IntegralIsogeny E A B
  line : DeRhamLine e (lieLattice A C.z) C.stable
  line' : DeRhamLine e (lieLattice B D.z) D.stable

attribute [local instance] PresentedPair.abelian PresentedPair.abelian'
  PresentedPair.action PresentedPair.action'

variable (η : K →ₐ[ℚ] ℂ) (T : EmbeddingType E)

def RealizedHeight (h : ℝ) : Prop :=
  ∃ (_ : E →ₐ[ℚ] K) (L : Type) (_ : Field L) (_ : NumberField L) (φ : K →ₐ[ℚ] L)
    (X : PresentedPair (fun i => φ.comp (typeLabel η T i))), h = faltingsHeight X.A

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2000000 in
theorem RealizedHeight.model {h : ℝ} (hr : RealizedHeight η T h) :
    ∃ A : EigenModel η T, A.C.height = h := by
  obtain ⟨ρ,L,hL,hF,φ,X,rfl⟩ := hr
  have hi := label_comp_injective (typeLabel_injective η T) φ
  let C := X.C.hodge X.sm hi X.U
  let D := X.D.hodge X.sm' hi X.U'
  let h₁ : ModuleObj (𝓞 E) C.A := X.action
  let h₂ : ModuleObj (𝓞 E) D.A := X.action'
  obtain ⟨u,hu,hu'⟩ := IntegralIsogeny.in_chart (C := C) (D := D) X.isogeny
    X.C.chart X.D.chart hi
  have hC : IntegralHodge _ C.lattice (u.stable hu) :=
    integral_of_line _ _ X.C.stable X.line
  have hD : IntegralHodge _ D.lattice (u.stable' hu') :=
    integral_of_line _ _ X.D.stable X.line'
  exact ⟨{ L := L, φ := φ, splits := ρ, C := C, D := D,
           pair := X.C.paired X.D X.sm X.sm' hi X.U X.U', isogeny := u,
           eigen := hu, eigen' := hu', primitive := X.C.primitive, primitive' := X.D.primitive,
           hodge := hC, hodge' := hD },rfl⟩

end Colmez
