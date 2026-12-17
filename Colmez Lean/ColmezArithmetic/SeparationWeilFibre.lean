import ColmezArithmetic.SeparationWeilModule

/-!
# Uniformization of the geometric fibre without an auxiliary field

The universal exponential and lattice are the original marked ones,
with points lifted through the cartesian square over the complex base.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E)

set_option maxHeartbeats 1600000 in
theorem fibre_uniform (hc : C.Covers) :
    ∃ U : Uniformisation (fibre σ B.A) (TorusSpace E), U.lattice = realLattice E Unit ∧
      ∀ z, atGeneric (O := ℂ) U.expMap z ≫ (projection σ B.A).left = (C.e z).left := by
  let p := (projection σ B.A).left
  let β : ComplexPoint (fibre σ B.A) ≃+ (Over.mk (complexBase σ) ⟶ B.A) := pointMap
  let u := β.symm.toAddMonoidHom.comp C.e
  have he (z : TorusSpace E) : β (u z) = C.e z := β.apply_symm_apply _
  have proj : (fun w => (u w).left ≫ p) = (fun w => (C.e w).left) :=
    funext fun z => (pointMap_left (u z)).symm.trans (congrArg Over.Hom.left (he z))
  have hol (z : TorusSpace E) : HolomorphicAt (fun w => (u w).left) z := by
    apply holomorphic_fibre (σ := σ) (A := B.A)
    change HolomorphicAt (fun w => (β (u w)).left) z
    simp only [he]
    exact hc.1 z
  have hi : IsHolomorphicImmersionAt (fun w => (u w).left) 0 := by
    refine ⟨hol 0,fun v hv => hc.2.1.2 v ?_⟩
    have h : IsFirstOrderConst (fun w => (u w).left ≫ p) 0 v := hv.comp_hom p
    rwa [proj] at h
  refine ⟨⟨u,realLattice E Unit,β.symm.surjective.comp C.onto,?_,?_,?_⟩,rfl,?_⟩
  · intro z
    rw [← β.injective.eq_iff,he,map_zero,C.kernel]
  · intro z
    rw [atGeneric_eq]
    exact immersive_at u hol hi z
  · intro W _ γ hγ
    let γ' := β.toAddMonoidHom.comp γ
    have h : HolomorphicAt (fun w => (γ' w).left) 0 := by
      rw [atGeneric_eq] at hγ
      have hf : (fun w => (γ' w).left) = fun w => (γ w).left ≫ p :=
        funext fun w => pointMap_left (γ w)
      rw [hf]
      exact hγ.comp_hom p
    obtain ⟨f,hf⟩ := hc.2.2 γ' h
    refine ⟨f,fun w => ?_⟩
    change β.symm (C.e (f w)) = γ w
    rw [hf]
    exact β.symm_apply_apply _
  · intro z
    rw [atGeneric_eq]
    exact congrFun proj z

end Colmez.Vacuum.IntegralSection.Chart
