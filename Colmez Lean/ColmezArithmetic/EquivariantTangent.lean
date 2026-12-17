import ColmezArithmetic.DiagonalChart
import Lib.CM.Colmez.PrimeToPDegree
import Lib.CM.Colmez.TangentMatrixAlgebra

/-!
# The tangent of a CM-linear homomorphism in eigencharts

Every integral scalar commutes with the homomorphism. On tangent
spaces this forces off-diagonal entries to vanish. A prime-to-p
factorization then forces the diagonal entries to be nonzero.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L}
    {V : A.left.Opens} {z : Fin n → Γ(A.left, V)}
    {V' : B.left.Opens} {z' : Fin n → Γ(B.left, V')}

def CMLinear (E : Type) [Field E] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (f : A ⟶ B) : Prop :=
  ∀ a : 𝓞 E, (a • 𝟙 A) ≫ f = f ≫ (a • 𝟙 B)

variable (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hw : IsLieChart B (genericBase L) V' z' (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))

set_option maxHeartbeats 1000000 in
theorem tangent_diagonal {f : A ⟶ B} [IsAdditive f] (hi : Function.Injective e)
    (hf : CMLinear E f) :
    ∃ c : Fin n → L, LinearMap.toMatrix' (tangentMapₗ f z' hz hw (genDualBase_eq L)) =
      Matrix.diagonal c := by
  let M := LinearMap.toMatrix' (tangentMapₗ f z' hz hw (genDualBase_eq L))
  refine ⟨fun i => M i i,?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ hij]
  obtain ⟨a,ha⟩ := labels_separate hi i j hij
  have h := toMatrix'_tangentMapₗ_comp (a • 𝟙 A) f hz hz hw (genDualBase_eq L)
  rw [toMatrix'_tangentMapₗ_congr (hf a) hz hw,
    toMatrix'_tangentMapₗ_comp f (a • 𝟙 B) hz hw hw (genDualBase_eq L),
    toMatrix'_tangentMapₗ_smul_id _ hz, toMatrix'_tangentMapₗ_smul_id _ hw] at h
  have h' := congrFun (congrFun h i) j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at h'
  have hzero : (e i a - e j a) * M i j = 0 := by
    rw [sub_mul,sub_eq_zero,mul_comm (e j a)]
    exact h'
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

set_option maxHeartbeats 1200000 in
theorem tangent_nonzero {f : A ⟶ B} [IsAdditive f] {D : ℕ} {c : Fin n → L}
    (hc : LinearMap.toMatrix' (tangentMapₗ f z' hz hw (genDualBase_eq L)) = Matrix.diagonal c)
    (hp : HasPrimeToPFactorisation (E := E) 2 f D hz hw) (i : Fin n) : c i ≠ 0 := by
  obtain ⟨δ,m,N,a,b,β,βt,_,_,u,v,hδ,_,hN,_,_,hβ,hf,hu,hv,_⟩ := hp
  have h := toMatrix'_tangentMapₗ_comp β βt hz hw hz (genDualBase_eq L)
  rw [toMatrix'_tangentMapₗ_congr hβ hz hz, toMatrix'_tangentMapₗ_smul_id _ hz,
    hv, hu, Matrix.diagonal_mul_diagonal] at h
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq] at h1
  have hn : N ≠ 0 := fun hn => hN (hn ▸ dvd_zero _)
  have hnu : u i ≠ 0 := by
    intro he
    have hn' : (N : L) ≠ 0 := Int.cast_ne_zero.mpr hn
    apply hn'
    simpa [he] using h1
  have h2 := toMatrix'_tangentMapₗ_comp f ((m : 𝓞 E) • 𝟙 B) hz hw hw (genDualBase_eq L)
  rw [toMatrix'_tangentMapₗ_congr hf hz hw,
    toMatrix'_tangentMapₗ_comp β (δ • 𝟙 B) hz hw hw (genDualBase_eq L),
    toMatrix'_tangentMapₗ_smul_id _ hw, toMatrix'_tangentMapₗ_smul_id _ hw,hc,hu] at h2
  have h3 := congrFun (congrFun h2 i) i
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq] at h3
  intro he
  rw [he,mul_zero] at h3
  exact mul_ne_zero ((map_ne_zero (e i)).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hδ)) hnu h3

end Colmez
