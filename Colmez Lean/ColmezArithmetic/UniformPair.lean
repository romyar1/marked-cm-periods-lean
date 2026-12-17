import ColmezArithmetic.PrimitiveEigen
import ColmezArithmetic.DiagonalPeriods
import ColmezArithmetic.HodgeCharts
import Lib.CM.Colmez.LieChartInt

/-!
# Paired Hodge charts from dual equivariant complex uniformizations

The two lattices and the exponential maps are prescribed before
the period matrices are constructed. In particular the construction
does not replace a kernel by an abstractly isomorphic lattice.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {Λ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (C : PrimitiveEigen A e) (D : PrimitiveEigen B e)

namespace PrimitiveEigen

theorem integer_chart {V : A.left.Opens} {z : Fin n → Γ(A.left, V)}
    (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a)) :
    letI : ModuleObj ℤ A := New.instModuleObjInt
    IsLieChart A (genericBase L) V z
      (fun a : ℤ => (a : of L) • (1 : Matrix (Fin n) (Fin n) (of L))) := by
  let : ModuleObj ℤ A := New.instModuleObjInt
  refine isLieChart_int hz.1 ?_ ?_
  · intro _ _ _ h
    exact (hz.2 h).1
  · intro _ _ _ h _ _ _ _ x hy hx
    exact ((hz.2 h).2 hy).2 x hx

structure Metrics (C : PrimitiveEigen A e) (U : ∀ σ, CMExponential A e σ (Λ σ)) where
  t : (L →+* ℂ) → Fin n → ℂ
  κ : (L →+* ℂ) → ℝ
  regular : ∀ σ i, t σ i ≠ 0
  pos : ∀ σ, 0 < κ σ
  datum : ∀ σ, IsPeriodDatumOn A C.z σ (U σ).u (Λ σ) (Matrix.diagonal (t σ)) (κ σ)

def metrics (hi : Function.Injective e) (U : ∀ σ, CMExponential A e σ (Λ σ)) : C.Metrics U := by
  choose t κ h₁ h₂ h₃ using fun σ => (U σ).periods hi C.chart
  exact ⟨t,κ,h₁,h₂,h₃⟩

def hodge (h : SmoothOfRelativeDimension n A.hom) (hi : Function.Injective e)
    (U : ∀ σ, CMExponential A e σ (Λ σ)) : HodgeChart L n :=
  ⟨A,h,C.V,C.z,(fun a : ℤ => (a : of L) • (1 : Matrix (Fin n) (Fin n) (of L))),integer_chart (e := e) C.chart,(C.metrics hi U).t,(C.metrics hi U).regular,
    (C.metrics hi U).κ,(C.metrics hi U).pos⟩

theorem paired (h : SmoothOfRelativeDimension n A.hom) (h' : SmoothOfRelativeDimension n B.hom)
    (hi : Function.Injective e) (U : ∀ σ, CMExponential A e σ (Λ σ))
    (U' : ∀ σ, CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing (Fin n)).dualSubmodule (Λ σ))) :
    (C.hodge h hi U).Paired (D.hodge h' hi U') := by
  intro σ
  let := (U σ).lattice
  exact ⟨(U σ).u,(U' σ).u,Λ σ,inferInstance,inferInstance,
    (C.metrics hi U).datum σ,(D.metrics hi U').datum σ⟩

end PrimitiveEigen
end Colmez
