import ColmezArithmetic.GoodSchemeCoordinates
import ColmezArithmetic.GoodPointTangent

/-!
# Comparing the generic tangent vector with the universal formal point
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat TrivSqZeroExt
  Local.Good Local.SeriesPoint
open scoped Classical
attribute [local instance] periodPrime

variable {L : Type} [Field L] [NumberField L] {n : ℕ} {C : HodgeChart L n}
    (p : Nat.Primes) (φ : L →+* PadicAlgCl p.val)

def completed : L →+* ℂ_[p.val] := UniformSpace.Completion.coeRingHom.comp φ

theorem jetBase :
    Spec.map ((𝟙 (of L) ≫ ofHom (completed p φ)) ≫ ofHom (inlHom ℂ_[p.val] ℂ_[p.val])) ≫
      genericBase L = dualBase (ofHom (integralAt p φ)) (valRingCp p.val).subtype := by
  rw [genericBase,← Spec.map_comp,dualBase]
  rfl

variable {p φ} (D : C.OriginChart p φ)

theorem OriginChart.jet_value (v : Fin n → ℂ_[p.val]) (t : Fin n) :
    tangentCoords D.w (jetPoint (ofHom (integralAt p φ)) (valRingCp p.val).subtype v ≫
      D.affine.universal) t = inr (v t) := by
  let b := ofHom (integralAt p φ)
  let ψ := (valRingCp p.val).subtype
  have h₀ : LandsIn (0 : Over.mk (dualBase b ψ) ⟶ C.A).left D.affine.W := by
    have h := D.affine.zero.comp (basePoint b ψ).left
    change LandsIn (basePoint b ψ ≫ (0 : Over.mk (Spec.map b) ⟶ C.A)).left D.affine.W at h
    rw [comp_zero] at h
    exact h
  have hy : LandsIn (jetPoint b ψ v ≫ D.affine.universal).left D.affine.W :=
    (D.affine.lands D.affine.universal_based).comp (jetPoint b ψ v).left
  obtain ⟨i,hi⟩ := D.restrict
  have he := D.affine.jet_universal ψ v t
  rw [hi,tangentCoords,PointFn.ofSection_map _ _ hy,PointFn.ofSection_map _ _ h₀] at he
  exact he

theorem OriginChart.jet_lattice (m : C.lattice) :
    jetPoint (ofHom (integralAt p φ)) (valRingCp p.val).subtype (C.originValue p φ D m) ≫
      D.affine.universal =
    dualBaseChange (completed p φ) (genDualBase_eq L) (jetBase p φ) ≫
      tangentOf C.chart (genDualBase_eq L) m.val := by
  rw [← tangentOf_baseChange]
  refine (existsUnique_tangent D.chart (jetBase p φ) (C.originValue p φ D m)).unique
    ⟨jet_infinitesimal _ _ D.affine.universal_based,fun i => ?_⟩
    ⟨isInfinitesimal_tangentOf _ _ _,fun i => ?_⟩
  · rw [D.jet_value,snd_inr]
  exact congrFun (chartChange_baseChange D.w (completed p φ) C.chart D.chart (genDualBase_eq L)
    (jetBase p φ) m.val) i

end Colmez.HodgeChart
