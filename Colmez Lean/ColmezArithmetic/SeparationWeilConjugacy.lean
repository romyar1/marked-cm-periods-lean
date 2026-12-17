import ColmezArithmetic.SeparationWeilReading

/-!
# Galois equivariance of the analytic commutator

All the line bundles, comparison frames and their transition functions
are defined over the one integral base. The scalar at a division pair
therefore transforms by the coefficient automorphism.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
open Refinement WeilComparison
namespace WeilComparison
variable {L : Type} [Field L] [NumberField L] {σ : L →+* ℂ} (ρ : ℂ ≃+* ℂ)

def changePoint (σ : L →+* ℂ) :
    Over.mk (complexBase ((ρ : ℂ →+* ℂ).comp σ)) ⟶ Over.mk (complexBase σ) :=
  Over.homMk (specMap (ρ : ℂ →+* ℂ)) (by
    change specMap (ρ : ℂ →+* ℂ) ≫ complexBase σ = complexBase _
    rw [specMap,complexBase,complexBase,← Spec.map_comp]
    rfl)

omit [NumberField L] in
theorem triple_change {A : Over (Spec (of (𝓞 L)))} [AddObj A]
    {x y : Over.mk (complexBase σ) ⟶ A}
    {u v : Over.mk (complexBase ((ρ : ℂ →+* ℂ).comp σ)) ⟶ A}
    (hx : u.left = specMap (ρ : ℂ →+* ℂ) ≫ x.left)
    (hy : v.left = specMap (ρ : ℂ →+* ℂ) ≫ y.left) :
    (lift u (lift v (0 : _ ⟶ A))).left = specMap (ρ : ℂ →+* ℂ) ≫ (lift x (lift y (0 : _ ⟶ A))).left := by
  have he : u = changePoint ρ σ ≫ x := Over.OverMorphism.ext hx
  have hf : v = changePoint ρ σ ≫ y := Over.OverMorphism.ext hy
  change _ = (changePoint ρ σ ≫ lift x (lift y (0 : _ ⟶ A))).left
  simp [he,hf]

omit [NumberField L] in
theorem zero_change (A : Over (Spec (of (𝓞 L)))) [AddObj A] :
    (0 : Over.mk (complexBase ((ρ : ℂ →+* ℂ).comp σ)) ⟶ A).left =
    specMap (ρ : ℂ →+* ℂ) ≫ (0 : Over.mk (complexBase σ) ⟶ A).left := by
  change _ = (changePoint ρ σ ≫ (0 : Over.mk (complexBase σ) ⟶ A)).left
  rw [comp_zero]

end WeilComparison
namespace IntegralSection.Chart
variable {E F L : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A}
    {σ : L →+* ℂ} (ρ : ℂ ≃+* ℂ) (C : H.Chart σ E)
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) F)
    (R : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    (R' : AnalyticFrame (fun z => (C'.e z).left) H.bundle)
    {D : RealComplexForm (TorusSpace E)} {χ : TorusSpace E → ℂ}
    {D' : RealComplexForm (TorusSpace F)} {χ' : TorusSpace F → ℂ}

set_option maxHeartbeats 2000000 in
theorem comm_conjugate (hp : H.bundle.picClass.ParallelogramLaw)
    (hc : C.Covers) (hc' : C'.Covers) (aut : R.Multiplier (realLattice E Unit) D χ)
    (aut' : R'.Multiplier (realLattice F Unit) D' χ')
    (hD : IsAppellHumbert (L := realLattice E Unit) D χ)
    (hD' : IsAppellHumbert (L := realLattice F Unit) D' χ')
    {N : ℕ} {x y : TorusSpace E} {v w : TorusSpace F}
    (hx : N • x ∈ realLattice E Unit) (hy : N • y ∈ realLattice E Unit)
    (hv : N • v ∈ realLattice F Unit) (hw : N • w ∈ realLattice F Unit)
    (he : (C'.e v).left = specMap (ρ : ℂ →+* ℂ) ≫ (C.e x).left)
    (hf : (C'.e w).left = specMap (ρ : ℂ →+* ℂ) ≫ (C.e y).left) :
    D'.riemannPhase (N • v) w = ρ (D.riemannPhase (N • x) y) := by
  obtain ⟨u,hu⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero (comm_class H.bundle N hp)
  let i := C.index x
  let j := C.index y
  let k := C.index 0
  have hi := C.inside x
  have hj := C.inside y
  have hk := C.inside 0
  have h₀ : (C'.e 0).left = specMap (ρ : ℂ →+* ℂ) ≫ (C.e 0).left := by
    rw [map_zero,map_zero,zero_change]
  have h := C.comm_reading R x y hc aut hD hu hx hy i j k hi hj hk
  have h' := C'.comm_reading R' v w hc' aut' hD' hu hv hw i j k
    (by rw [he]; exact hi.comp _) (by rw [hf]; exact hj.comp _) (by rw [h₀]; exact hk.comp _)
  rw [map_zero] at hk
  have hi' := comm_inside H.bundle (C.e x) (C.e y) i j k
    ((map_nsmul C.e N x).symm.trans ((C.kernel _).mpr hx))
    ((map_nsmul C.e N y).symm.trans ((C.kernel _).mpr hy)) hi hj hk
  have hk' := rosati_zero H.bundle (N : ℤ) (N : ℤ) hk
  let f := ofHom (ρ : ℂ →+* ℂ)
  rw [triple_change ρ he hf,zero_change ρ,hu.1.1 _ f _ hi',hu.1.1 _ f _ hk',h] at h'
  change ρ (_ * _) = _ * ρ _ at h'
  rw [map_mul] at h'
  exact mul_right_cancel₀ ((map_ne_zero ρ).mpr (hu.2 _ _ _ hk').ne_zero) h'.symm

end IntegralSection.Chart
end Colmez.Vacuum
