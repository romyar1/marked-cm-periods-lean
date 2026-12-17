import ColmezArithmetic.TypeEnumeration
import ColmezArithmetic.ProjectionNorm
import Lib.CM.Colmez.EigenChart

/-!
# A CM eigenchart from the complex action

Smoothness gives a chart without any choice of eigenvectors. Distinct
field embeddings are already separated by algebraic integers. The
diagonal complex action thus supplies a rational diagonal chart.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}

theorem labels_separate {e : Fin n → E →ₐ[ℚ] L} (hi : Function.Injective e)
    (i j : Fin n) (hij : i ≠ j) : ∃ a : 𝓞 E, e i a ≠ e j a := by
  by_contra! h
  exact hij (hi (integralLabel_injective (RingHom.ext fun a => RingOfIntegers.ext (h a))))

variable {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]

def ComplexType (A : Over (Spec (of (𝓞 L)))) [AddObj A] [ModuleObj (𝓞 E) A]
    (e : Fin n → E →ₐ[ℚ] L) : Prop :=
  ∃ (σ : L →+* ℂ) (u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)),
    IsHolomorphicImmersionAt (fun v => (u v).left) 0 ∧
    ∀ (a : 𝓞 E) v, u ((Matrix.diagonal fun i => σ (e i a)).mulVec v) = a • u v

set_option maxHeartbeats 900000 in
theorem diagonal_chart (hd : SmoothOfRelativeDimension n A.hom)
    {e : Fin n → E →ₐ[ℚ] L} (hi : Function.Injective e) (h : ComplexType A e) :
    ∃ (V : A.left.Opens) (z : Fin n → Γ(A.left, V)),
      IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal (fun i => e i a)) := by
  obtain ⟨σ,u,hu,ha⟩ := h
  obtain ⟨V,z,m,hm⟩ := exists_isLieChart (O := 𝓞 E) hd (genericBase L)
  have hz : IsLieChart A (genericBase L) V z fun a => (m a).map (𝟙 (of L)) := hm (by simp)
  obtain ⟨V',hV,w,t,ht,hz',_⟩ := exists_eigenChart hz σ u hu (fun a i => e i a) ha
    (labels_separate hi)
  exact ⟨V',linearChart hV w z,hz'⟩

end Colmez
