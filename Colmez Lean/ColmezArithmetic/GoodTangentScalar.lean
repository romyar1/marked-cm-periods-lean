import ColmezArithmetic.HodgeCharts
import Lib.CM.Colmez.ChartChange

/-!
# The generic tangent vector in a diagonal CM chart
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat TrivSqZeroExt
open scoped Classical

variable {O L : Type} [Ring O] [Field L] [NumberField L] {n : ℕ} (C : HodgeChart L n)

def genericTangent (v : Fin n → L) := tangentOf C.chart (genDualBase_eq L) v

theorem genericTangent_inf (v : Fin n → L) :
    IsInfinitesimal (dualFst L) (C.genericTangent v) :=
  isInfinitesimal_tangentOf C.chart (genDualBase_eq L) v

theorem genericTangent_coord (v : Fin n → L) (i : Fin n) :
    (tangentCoords C.z (C.genericTangent v) i).snd = v i :=
  snd_tangentCoords_tangentOf C.chart (genDualBase_eq L) v i

variable [ModuleObj O C.A] {m : O → Matrix (Fin n) (Fin n) (of L)}

theorem tangent_scalar (h : IsLieChart C.A (genericBase L) C.V C.z m) (a : O)
    {d : Fin n → L} (he : m a = Matrix.diagonal d) (v : Fin n → L) :
    a • C.genericTangent v = C.genericTangent (d * v) := by
  have hy := C.genericTangent_inf v
  refine (existsUnique_tangent h (genDualBase_eq L) (d * v)).unique
    ⟨hy.smul a,fun i => ?_⟩ ⟨C.genericTangent_inf _,C.genericTangent_coord _⟩
  have hm : (m a).map (𝟙 (of L) ≫ ofHom (inlHom L L)) =
      Matrix.diagonal (fun i => (inl (d i) : TrivSqZeroExt L L)) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      rw [he,Matrix.map_apply,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
      rfl
    rw [he,Matrix.map_apply,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ hij]
    exact map_zero (inlHom L L)
  rw [h.tangentCoords_smul (genDualBase_eq L) hy a,hm,Matrix.mulVec_diagonal,snd_mul,
    snd_inl,fst_inl,smul_zero,add_zero,smul_eq_mul,C.genericTangent_coord]
  rfl

end Colmez.HodgeChart
