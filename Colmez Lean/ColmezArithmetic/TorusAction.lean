import ColmezArithmetic.ComplexSeparation
import ColmezArithmetic.IdealMaps
import Lib.CM.Colmez.PeriodAction

/-!
# Integral morphisms lifting complex CM multiplications

Surjectivity on a single complex fibre and smoothness of the source
let us read off both evaluation laws and CM linearity on the scheme.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}

def cmMul (e : Fin n → E →ₐ[ℚ] L) (σ : L →+* ℂ) (c : E) (v : Fin n → ℂ) :=
  fun i => σ (e i c) * v i

structure CMPoints (A : Over (Spec (of (𝓞 L)))) [AddObj A] [ModuleObj (𝓞 E) A]
    (e : Fin n → E →ₐ[ℚ] L) (σ : L →+* ℂ) where
  u : (Fin n → ℂ) → (Over.mk (complexBase σ) ⟶ A)
  onto : Function.Surjective u
  action : ∀ (a : 𝓞 E) v, u (cmMul e σ a v) = a • u v

variable {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] {Λ : Submodule ℤ (Fin n → ℂ)}

theorem cmMul_mul (a b : E) (v : Fin n → ℂ) :
    cmMul e σ a (cmMul e σ b v) = cmMul e σ (a * b) v := by
  ext i
  simp only [cmMul,map_mul,mul_assoc]

theorem cmMul_one (v : Fin n → ℂ) : cmMul e σ 1 v = v := by
  ext i
  simp [cmMul]

def CMExponential.points (U : CMExponential A e σ Λ) : CMPoints A e σ where
  u := U.u
  onto := U.surj
  action a v := by
    rw [← U.action]
    exact congrArg U.u (funext fun i => (Matrix.mulVec_diagonal (fun i => σ (e i a)) v i).symm)

namespace CMPoints
variable (X : CMPoints A e σ) (Y : CMPoints B e σ)

def Lifts (c : E) (f : A ⟶ B) : Prop := ∀ v, X.u v ≫ f = Y.u (cmMul e σ c v)

def Extensions : Prop :=
  ∀ c : E, (∀ v, X.u v = 0 → Y.u (cmMul e σ c v) = 0) →
    ∃ f : A ⟶ B, IsAdditive f ∧ X.Lifts Y c f

theorem linear {c : E} {f : A ⟶ B} (h : X.Lifts Y c f) : CMLinear E f := by
  intro a
  apply complex_hom_ext X.onto
  intro v
  rw [← Category.assoc,← Category.assoc,← smul_eq_comp_smul_id,← X.action,h,h,
    ← smul_eq_comp_smul_id,← Y.action,cmMul_mul,cmMul_mul,mul_comm c]

theorem compose {c d : E} {f : A ⟶ B} {g : B ⟶ A}
    (h : X.Lifts Y c f) (k : Y.Lifts X d g) {a : 𝓞 E} (he : c * d = a) :
    f ≫ g = a • 𝟙 A := by
  apply complex_hom_ext X.onto
  intro v
  rw [← Category.assoc,h,k,cmMul_mul,mul_comm d,he,X.action,smul_eq_comp_smul_id]

end CMPoints
end Colmez
