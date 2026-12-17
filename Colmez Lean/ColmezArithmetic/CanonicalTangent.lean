import Lib.CM.Colmez.ChartChange
import Lib.Shimura.AbelianScheme.NumberRingDimension
import SharedLean.CM.Galois

/-!
# The tangent representation at a complex embedding

The tangent space is the kernel on points over the dual numbers.
Scalar multiplication is induced by ε ↦ c ε. A generic Lie chart
identifies this vector space with the coordinate space and intertwines
the action of the integers of the CM field with its tangent matrices.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open TrivSqZeroExt SharedLean.CM
open scoped Classical
namespace Colmez
variable {L E : Type} [Field L] [NumberField L] [Field E] [NumberField E]

def tangentBase (σ : L →+* ℂ) : Spec (of (TrivSqZeroExt ℂ ℂ)) ⟶ Spec (of (𝓞 L)) :=
  Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) ≫ genericBase L

theorem tangentBase_eq (σ : L →+* ℂ) :
    Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) ≫ genericBase L = tangentBase σ := rfl

/-- The kernel of reduction from dual-number points to complex points. -/
def complexTangent (A : Over (Spec (of (𝓞 L)))) [AddObj A] (σ : L →+* ℂ) :
    AddSubgroup (Over.mk (tangentBase σ) ⟶ A) where
  carrier := {y | IsInfinitesimal (dualFst ℂ) y}
  zero_mem' := comp_zero _
  add_mem' := fun hy hx => isInfinitesimal_dualFst_add hy hx
  neg_mem' := by
    intro x hx
    change IsInfinitesimal (dualFst ℂ) x at hx
    change IsInfinitesimal (dualFst ℂ) (-x)
    unfold IsInfinitesimal at hx ⊢
    rw [AddGrpObj.comp_neg,hx,neg_zero]

section
variable {A : Over (Spec (of (𝓞 L)))} [AddObj A] (σ : L →+* ℂ)
    {O : Type} [Ring O] [ModuleObj O A] {n : ℕ}
    {V : A.left.Opens} {z : Fin n → Γ(A.left,V)} {m : O → Matrix (Fin n) (Fin n) (of L)}
    (hz : IsLieChart A (genericBase L) V z m)

instance tangentSMul : SMul ℂ (complexTangent A σ) where
  smul c x := ⟨dualScale (tangentBase_eq σ) c ≫ x.val,by
    have hx : IsInfinitesimal (dualFst ℂ) x.val := x.property
    exact IsInfinitesimal.precomp hx (dualScale (tangentBase_eq σ) c) rfl (𝟙 _) (by
      rw [Category.comp_id,← CommRingCat.ofHom_comp,fstHom_comp_epsScale])⟩

def tangentChartAdd : (Fin n → ℂ) ≃+ (complexTangent A σ) where
  toFun v := ⟨tangentOf hz (tangentBase_eq σ) v,isInfinitesimal_tangentOf hz (tangentBase_eq σ) v⟩
  invFun x i := (tangentCoords z x.val i).snd
  left_inv v := funext (snd_tangentCoords_tangentOf hz (tangentBase_eq σ) v)
  right_inv x := Subtype.ext (eq_tangentOf hz (tangentBase_eq σ) x.property).symm
  map_add' v w := Subtype.ext (tangentOf_add hz (tangentBase_eq σ) v w)

theorem tangentChartAdd_smul (a : ℂ) (v : Fin n → ℂ) :
    tangentChartAdd σ hz (a • v) = a • tangentChartAdd σ hz v :=
  Subtype.ext (tangentOf_smul hz (tangentBase_eq σ) a v)
end

section
variable {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] (σ : L →+* ℂ)

instance tangentModule : Module ℂ (complexTangent A σ) := by
  let d := IsAbelianScheme.exists_relativeDimension_numberRing A
  let c := exists_isLieChart (O := ℤ) d.choose_spec (genericBase L)
  let z := c.choose_spec.choose
  let m := c.choose_spec.choose_spec.choose
  have hz : IsLieChart A (genericBase L) c.choose z (fun a => (m a).map (𝟙 (of L))) :=
    c.choose_spec.choose_spec.choose_spec (by simp)
  exact Function.Surjective.module ℂ (tangentChartAdd σ hz).toAddMonoidHom
    (tangentChartAdd σ hz).surjective (tangentChartAdd_smul σ hz)

variable {O : Type} [Ring O] [ModuleObj O A] {n : ℕ}
    {V : A.left.Opens} {z : Fin n → Γ(A.left,V)} {m : O → Matrix (Fin n) (Fin n) (of L)}
    (hz : IsLieChart A (genericBase L) V z m)

def tangentChart : (Fin n → ℂ) ≃ₗ[ℂ] (complexTangent A σ) where
  toAddEquiv := tangentChartAdd σ hz
  map_smul' := tangentChartAdd_smul σ hz

theorem tangentChart_action (a : O) (v : Fin n → ℂ) :
    (tangentChart σ hz (((m a).map σ).mulVec v)).val =
      a • (tangentChart σ hz v).val := by
  let ht := tangentBase_eq σ
  have hy := isInfinitesimal_tangentOf hz ht v
  refine (existsUnique_tangent hz ht _).unique
    ⟨isInfinitesimal_tangentOf hz ht _,snd_tangentCoords_tangentOf hz ht _⟩
    ⟨hy.smul a,fun i => ?_⟩
  change (tangentCoords z (a • tangentOf hz ht v) i).snd = _
  rw [hz.tangentCoords_smul ht hy a]
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,snd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((inl (σ (m a i j)) : TrivSqZeroExt ℂ ℂ) *
    tangentCoords z (tangentOf hz ht v) j).snd = _
  simp [snd_tangentCoords_tangentOf,mul_comm]

end

/-- A basis of the complex tangent space indexed by the given type,
on whose axes the integral action has the specified characters. -/
def HasTangentType (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (σ : L →+* ℂ) (S : EmbeddingType E) : Prop :=
  ∃ F : (↥S.val → ℂ) ≃ₗ[ℂ] (complexTangent A σ), ∀ (a : 𝓞 E) (v : ↥S.val → ℂ),
    (F (fun i => i.val (a : E) * v i)).val = a • (F v).val

end Colmez
