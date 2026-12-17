import ColmezArithmetic.SeparationIntegralLift

/-!
# The complex uniformization after extending the coefficient field

The universal property, immersion, kernel and projection are
inherited from the chosen exponential of the integral model.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} (R : M.Extension) (e : R.k →+* ℂ) (K : H.Chart τ F)
    (he : e.comp R.κ = τ)

abbrev expLift := (R.onPoints e he).symm.toAddMonoidHom.comp K.e

theorem expLift_eq (z : TorusSpace F) :
    (R.expLift e K he z).left ≫ (R.π e).left ≫ R.p.left = (K.e z).left := by
  rw [← R.onPoints_left e he]
  exact congrArg CommaMorphism.left ((R.onPoints e he).apply_symm_apply (K.e z))

set_option maxHeartbeats 1350000 in
def uniformOf (hk : K.Covers) : R.Uniform e K := by
  let u := R.expLift e K he
  let p : (R.complexFibre e).left ⟶ B.A.left := (R.π e).left ≫ R.p.left
  have proj : (fun w => (u w).left ≫ p) = (fun w => (K.e w).left) :=
    funext (R.expLift_eq e K he)
  have hol (z : TorusSpace F) : HolomorphicAt (fun w => (u w).left) z := by
    apply HasGermAt.of_complexFibre ((R.complexChange e).isPullback.paste_horiz R.change.isPullback)
      (fun w => Over.w (u w))
    change HolomorphicAt (fun w => (u w).left ≫ p) z
    rw [proj]
    exact hk.1 z
  have hi : IsHolomorphicImmersionAt (fun w => (u w).left) 0 := by
    refine ⟨hol 0,fun v hv => hk.2.1.2 v ?_⟩
    have h : IsFirstOrderConst (fun w => (u w).left ≫ p) 0 v := hv.comp_hom p
    rwa [proj] at h
  refine ⟨⟨u,realLattice F Unit,?_,?_,?_,?_⟩,?_⟩
  · exact (R.onPoints e he).symm.surjective.comp K.onto
  · intro z
    rw [← K.kernel]
    exact (map_eq_zero_iff _ (R.onPoints e he).symm.injective).symm
  · intro z
    rw [atGeneric_eq]
    exact immersive_at u hol hi z
  · intro W _ γ hγ
    let γ' := (R.onPoints e he).toAddMonoidHom.comp γ
    have h : HolomorphicAt (fun w => (γ' w).left) 0 := by
      rw [atGeneric_eq] at hγ
      have hf : (fun w => (γ' w).left) = fun w => (γ w).left ≫ p :=
        funext fun w => R.onPoints_left e he (γ w)
      rw [hf]
      exact hγ.comp_hom p
    obtain ⟨f,hf⟩ := hk.2.2 γ' h
    refine ⟨f,fun w => ?_⟩
    change (R.onPoints e he).symm (K.e (f w)) = γ w
    rw [hf]
    exact (R.onPoints e he).symm_apply_apply _
  · intro z
    change (atGeneric u z ≫ (R.π e).left) ≫ R.p.left = _
    rw [Category.assoc,atGeneric_eq]
    exact R.expLift_eq e K he z

end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
