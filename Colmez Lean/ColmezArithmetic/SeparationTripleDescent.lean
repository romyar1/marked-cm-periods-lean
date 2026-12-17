import ColmezArithmetic.SeparationRefineVisible
import Lib.Shimura.Uniformisation.HolomorphicPair

/-!
# Periodic descent on an arbitrary product of abelian schemes

A surjective holomorphic presentation with a lattice kernel suffices.
The argument uses faithful flatness only over the complex point.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Refinement
variable {L : Type} [Field L] [NumberField L] {σ : L →+* ℂ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A]
    {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V} [IsFullRankLattice Λ]
    {n : ℕ} (hd : SmoothOfRelativeDimension n A.hom)
    (e : V →+ (Over.mk (complexBase σ) ⟶ A))
    (ker : ∀ z, e z = 0 ↔ z ∈ Λ) (onto : Function.Surjective e)
    (hol : ∀ z, HolomorphicAt (fun w => (e w).left) z)
    {I : Type} (D : LineBundle A.left I)
    (F : AnalyticFrame (fun z => (e z).left) D)

abbrev overPoint (σ : L →+* ℂ) := (Over.map (complexBase σ)).obj (𝟙_ (Over (Spec (of ℂ))))

def liftBase (σ : L →+* ℂ) : Over.mk (complexBase σ) ≅ overPoint σ :=
  Over.isoMk (Iso.refl _) (by simp [overPoint])

abbrev fibre (σ : L →+* ℂ) (A : Over (Spec (of (𝓞 L)))) := (Over.pullback (complexBase σ)).obj A

abbrev projection (σ : L →+* ℂ) (A : Over (Spec (of (𝓞 L)))) :=
  (Over.mapPullbackAdj (complexBase σ)).counit.app A

def pointMap : ComplexPoint (fibre σ A) ≃+ (Over.mk (complexBase σ) ⟶ A) :=
  let g := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ)
  { toFun := fun x => (liftBase σ).hom ≫ g.pointEquiv x
    invFun := fun x => g.pointEquiv.symm ((liftBase σ).inv ≫ x)
    left_inv := by intro x; simp
    right_inv := by intro x; simp
    map_add' := by intros; rw [map_add,comp_add] }

omit [NumberField L] in
theorem pointMap_left (x : ComplexPoint (fibre σ A)) :
    (pointMap x).left = x.left ≫ (projection σ A).left := by
  change 𝟙 _ ≫ x.left ≫ (projection σ A).left = _
  rw [Category.id_comp]

omit [NumberField L] in
set_option maxHeartbeats 1100000 in
theorem holomorphic_fibre {W : Type} [FinComplexSpace W] {z : W}
    {p : W → ComplexPoint (fibre σ A)} (h : HolomorphicAt (fun w => (pointMap (p w)).left) z) :
    HolomorphicAt (fun w => (p w).left) z := by
  let u (w : W) := pointMap (p w)
  let v : Over.mk (complexBase σ) ⟶ Over.mk (complexBase σ) := 𝟙 _
  have h₀ : HolomorphicAt (fun _ : W => v.left) z := by
    intro D g _ hg
    exact ⟨Filter.Eventually.of_forall (fun _ => hg),analyticAt_const⟩
  have hh := HolomorphicAt.pair_over_spec (φ := u) (ψ := fun _ => v) h h₀
  suffices he : (fun w => (lift (u w) v).left) = (fun w => (p w).left) by rwa [he] at hh
  funext w
  let g := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ)
  apply g.isPullback.hom_ext
  · exact (congrArg Over.Hom.left (lift_fst (u w) v)).trans (pointMap_left (p w))
  · exact (congrArg Over.Hom.left (lift_snd (u w) v)).trans (Over.w (p w)).symm

include hd ker onto hol in
set_option maxHeartbeats 1600000 in
theorem trivial_of_periods
    (per : ∀ (z w : V) (i : I), e z = e w → LandsIn (e z).left (D.opens i) →
      F.value z i = F.value w i)
    (h₀ : D.picClass.pull (0 : 𝟙_ (Over (Spec (of (𝓞 L)))) ⟶ A).left = 0)
    (hz : D.picClass.pull ((2 : ℕ) • 𝟙 A).left = 0) : D.picClass = 0 := by
  let g := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ)
  let p := (projection σ A).left
  let U := fibre σ A
  let β : ComplexPoint U ≃+ (Over.mk (complexBase σ) ⟶ A) := pointMap
  let E := β.symm.toAddMonoidHom.comp e
  have he (z : V) : β (E z) = e z := β.apply_symm_apply _
  have hq (z : V) : (E z).left ≫ p = (e z).left :=
    (pointMap_left (E z)).symm.trans (congrArg Over.Hom.left (he z))
  apply Pic.eq_zero_of_pull_abelian_fibre_eq_zero _ (IntegralSection.complexMap_injective σ)
    A g.isPullback h₀
  have hdim : SmoothOfRelativeDimension n U.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback g.isPullback hd
  obtain ⟨hf,het⟩ := finiteEtale_nsmul_of_dimension hdim (m := 2) (by norm_num)
  let D' := D.pull p
  have hz' : D'.picClass.pull ((2 : ℕ) • 𝟙 U).left = 0 := by
    rw [show D'.picClass = D.picClass.pull p from (Pic.pull_picClass ..).symm,
      ← Pic.pull_comp,g.nsmul_id_comp,Pic.pull_comp,hz,map_zero]
  obtain ⟨u,hu⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero (by rw [Pic.pull_picClass] at hz'; exact hz')
  have hp (z : V) : HolomorphicAt (fun w => (E w).left) z := by
    apply holomorphic_fibre (σ := σ) (A := A)
    change HolomorphicAt (fun w => (β (E w)).left) z
    simp only [he]
    exact hol z
  have hk (z : V) : E z = 0 ↔ z ∈ Λ := by rw [← β.injective.eq_iff,he,map_zero,ker]
  let F' := F.pull (q := fun z => (E z).left) p (ContinuousLinearMap.id ℂ V) hq
  rw [Pic.pull_picClass]
  refine descends _ D' hu (double_invariant (Λ := Λ) D' E hk
    (β.symm.surjective.comp onto) hp F' ?_ hu)
  intro z w i h hi
  have h' : e z = e w := by rw [← he,← he,h]
  exact per z w i h' (by rw [← hq]; exact landsIn_preimage.mp hi)

end Colmez.Vacuum.Refinement
