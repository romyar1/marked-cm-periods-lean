import ColmezArithmetic.GoodSchemeJet
import ColmezArithmetic.GoodReadingJet
import Lib.CM.Colmez.PeriodChartChange
import Lib.CM.Colmez.HodgeDualPair

/-!
# Comparison with the first derivatives of the actual period datum
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat TrivSqZeroExt
  Local.Good Local.SeriesPoint Local.FrameReading
open scoped Classical
attribute [local instance] periodPrime

variable {L : Type} [Field L] [NumberField L] {n : ℕ} {C : HodgeChart L n}
    {p : Nat.Primes} {φ : L →+* PadicAlgCl p.val} (D : C.OriginChart p φ)
    (ξ : ℂ ≃+* ℂ_[p.val])

def complexPlace (p : Nat.Primes) (φ : L →+* PadicAlgCl p.val) (ξ : ℂ ≃+* ℂ_[p.val]) :
    L →+* ℂ := ξ.symm.toRingHom.comp (completed p φ)

theorem complexJetBase :
    Spec.map ((𝟙 (of L) ≫ ofHom (complexPlace p φ ξ)) ≫ ofHom (inlHom ℂ ℂ)) ≫
      genericBase L = dualBase (ofHom (integralAt p φ)) (complexScalar ξ) := by
  rw [genericBase,← Spec.map_comp,dualBase]
  rfl

theorem OriginChart.complex_jet_value (ψ : valRingCp p.val →+* ℂ)
    (v : Fin n → ℂ) (t : Fin n) :
    tangentCoords D.w (jetPoint (ofHom (integralAt p φ)) ψ v ≫
      D.affine.universal) t = inr (v t) := by
  let b := ofHom (integralAt p φ)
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

def OriginChart.change (v : Fin n → L) : Fin n → L :=
  chartChange D.w C.chart (genDualBase_eq L) v

set_option maxHeartbeats 500000 in
theorem OriginChart.complex_jet (e : (Fin n → ℂ) →+ (Over.mk
      (New.Arakelov.complexBase (complexPlace p φ ξ)) ⟶ C.A))
    {Λ : Submodule ℤ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ} {κ : ℝ}
    (he : IsPeriodDatumOn C.A C.z (complexPlace p φ ξ) e Λ P κ) (v : Fin n → L) :
    IsJet (fun w => (e w).left) 0 (LinearMap.applyₗ (P.mulVec (complexPlace p φ ξ ∘ v)))
      (jetPoint (ofHom (integralAt p φ)) (complexScalar ξ) (complexPlace p φ ξ ∘ D.change v) ≫
        D.affine.universal).left := by
  let σ := complexPlace p φ ξ
  obtain ⟨_,_,_,hh,_,_,hd,_⟩ := he
  obtain ⟨t,ht,y,hjet,hy,hz⟩ := exists_tangent_of_jet (O := ℤ) σ e (hh 0) (P.mulVec (σ ∘ v))
  have hb := complexJetBase (φ := φ) ξ
  have ht' : t = dualBase (ofHom (integralAt p φ)) (complexScalar ξ) := by
    rw [Category.id_comp] at hb
    exact ht.symm.trans hb
  clear ht
  subst t
  have heq : y = tangentOf C.chart hb (σ ∘ v) :=
    (existsUnique_tangent C.chart hb (σ ∘ v)).unique
      ⟨hy,fun i => (hz C.z C.chart i).trans (hd (σ ∘ v) i)⟩
      ⟨isInfinitesimal_tangentOf _ _ _,snd_tangentCoords_tangentOf _ _ _⟩
  have heq' : (jetPoint (ofHom (integralAt p φ)) (complexScalar ξ) (σ ∘ D.change v) ≫
      D.affine.universal) = tangentOf C.chart hb (σ ∘ v) := by
    refine (existsUnique_tangent D.chart hb (σ ∘ D.change v)).unique
      ⟨jet_infinitesimal _ _ D.affine.universal_based,fun i => ?_⟩
      ⟨isInfinitesimal_tangentOf _ _ _,fun i => ?_⟩
    · rw [D.complex_jet_value,snd_inr]
    exact congrFun (chartChange_baseChange D.w σ C.chart D.chart (genDualBase_eq L) hb v) i
  rw [heq.trans heq'.symm] at hjet
  exact hjet

end Colmez.HodgeChart
