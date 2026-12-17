import ColmezArithmetic.SeparationSeedUniform
import Lib.CM.Colmez.HolomorphicFibreLift

/-!
# Lifting one exponential from the integral model

The complex points on the chosen coefficient field are the very
same points of the integral abelian scheme. Holomorphy lifts
through the cartesian square and the universal property descends
through its projection. Translation supplies immersion away from
the origin, as in Axiom Math c578e9b1, Apache 2.0,
`Lib/Shimura/Uniformisation/LieExponential.lean`.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
variable {V : Type} [FinComplexSpace V] {Y : Over (Spec (of ℂ))} [AddObj Y]

theorem immersive_at (u : V →+ ComplexPoint Y)
    (hh : ∀ z, HolomorphicAt (fun w => (u w).left) z)
    (hi : IsHolomorphicImmersionAt (fun w => (u w).left) 0) (z : V) :
    IsHolomorphicImmersionAt (fun w => (u w).left) z := by
  refine ⟨hh z,fun v hv => ?_⟩
  have hs : IsFirstOrderConst (fun w => (u (-z + w)).left) z v := by
    simpa [IsFirstOrderConst,← Over.comp_left,add_comm,AddMonObj.comp_add] using
      hv.comp_hom (translation (-u z)).left
  have hd : HasFDerivAt (fun w : V => -z + w) (ContinuousLinearMap.id ℂ V) z :=
    (hasFDerivAt_id (𝕜 := ℂ) z).const_add _
  have hc : IsFirstOrderConst (fun w => (u w).left) (-z + z) v :=
    (isJet_comp_iff hd (hh (-z+z))).mp hs
  exact hi.2 v (by simpa only [neg_add_cancel] using hc)

namespace IntegralSection.Chart
attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} (R : M.Extension) (e : R.k →+* ℂ) (K : H.Chart τ F)

def Covers : Prop :=
  (∀ z, HolomorphicAt (fun w => (K.e w).left) z) ∧
  IsHolomorphicImmersionAt (fun w => (K.e w).left) 0 ∧
  ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase τ) ⟶ B.A)),
    HolomorphicAt (fun v => (γ v).left) 0 →
      ∃ f : W →L[ℂ] TorusSpace F, ∀ z, K.e (f z) = γ z

namespace Marker.Extension
attribute [local instance] Marker.field Marker.number Extension.field Extension.number

variable (he : e.comp R.κ = τ)

include he in
theorem complex_base : specMap e ≫ R.base = complexBase τ := by
  rw [base,← Category.assoc,← Spec.map_comp]
  change specMap (e.comp R.κ) ≫ genericBase L = _
  rw [he,← Spec.map_comp]
  rfl

abbrev pointsOver := (Over.map R.base).obj ((Over.map (specMap e)).obj
  (𝟙_ (Over (Spec (of ℂ)))))

def onBase : Over.mk (complexBase τ) ≅ R.pointsOver e :=
  Over.isoMk (Iso.refl _) (by simp [pointsOver,R.complex_base e he])

def onPoints : ComplexPoint (R.complexFibre e) ≃+ (Over.mk (complexBase τ) ⟶ B.A) where
  toFun x := (R.onBase e he).hom ≫ R.change.pointEquiv ((R.complexChange e).pointEquiv x)
  invFun y := (R.complexChange e).pointEquiv.symm
    (R.change.pointEquiv.symm ((R.onBase e he).inv ≫ y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by rw [map_add,map_add,AddMonObj.comp_add]

lemma onPoints_left (x : ComplexPoint (R.complexFibre e)) :
    (R.onPoints e he x).left = x.left ≫ (R.π e).left ≫ R.p.left := by
  change 𝟙 _ ≫ (x.left ≫ (R.π e).left) ≫ R.p.left = _
  rw [Category.id_comp,Category.assoc]

end Marker.Extension
end IntegralSection.Chart
end Colmez.Vacuum
