import SharedLean.LatticeProduct
import Lib.Shimura.Uniformisation.HolomorphicPair
import Lib.Shimura.AbelianScheme.CubeSmallExt

/-!
# Uniformizing a product of two different complex abelian varieties

We retain the two prescribed exponentials and their product lattice.
Projection of jets gives injectivity of the differential.
-/
noncomputable section
open New CategoryTheory AlgebraicGeometry CommRingCat SharedLean
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Colmez.Graph
variable {A B : Over (Spec (of ℂ))} [AddObj A] [AddObj B]
    {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    (u : Uniformisation A V) (v : Uniformisation B W)

def exponential : V × W →+ ComplexPoint (A ⊗ B) where
  toFun z := lift (u.expMap z.1) (v.expMap z.2)
  map_zero' := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  map_add' x y := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst,lift_snd,AddMonObj.add_comp,Prod.fst_add,Prod.snd_add,map_add]

theorem project_first (z : V × W) :
    (exponential u v z).left ≫ (fst A B).left = (u.expMap z.1).left :=
  congrArg CommaMorphism.left (lift_fst (u.expMap z.1) (v.expMap z.2))

theorem project_second (z : V × W) :
    (exponential u v z).left ≫ (snd A B).left = (v.expMap z.2).left :=
  congrArg CommaMorphism.left (lift_snd (u.expMap z.1) (v.expMap z.2))

theorem at_point (z : V) :
    IsHolomorphicImmersionAt (fun w => (u.expMap w).left) z := by
  have h := u.immersive z
  rwa [atGeneric_eq] at h

theorem immersive (z : V × W) :
    IsHolomorphicImmersionAt (atGeneric (O := ℂ) (exponential u v)) z := by
  rw [atGeneric_eq]
  let f := ContinuousLinearMap.fst ℂ V W
  let g := ContinuousLinearMap.snd ℂ V W
  refine ⟨HolomorphicAt.pair (φ := fun w => u.expMap (f w)) (ψ := fun w => v.expMap (g w))
    (((at_point u (f z)).1).comp (f.analyticAt z)) (((at_point v (g z)).1).comp (g.analyticAt z)),
    fun w hw => ?_⟩
  apply Prod.ext
  · apply (at_point u (f z)).2 (f w)
    apply (isJet_comp_iff f.hasFDerivAt (at_point u (f z)).1).mp
    have h := hw.comp_hom (fst A B).left
    simp only [Category.assoc,project_first] at h
    exact h
  · apply (at_point v (g z)).2 (g w)
    apply (isJet_comp_iff g.hasFDerivAt (at_point v (g z)).1).mp
    have h := hw.comp_hom (snd A B).left
    simp only [Category.assoc,project_second] at h
    exact h

def post {X : Type} [FinComplexSpace X] (γ : X →+ ComplexPoint A)
    (f : A ⟶ B) [IsAdditive f] : X →+ ComplexPoint B :=
  AddMonoidHom.mk' (fun z => γ z ≫ f) (by intro x y; rw [map_add,AddMonObj.add_comp])

theorem post_hol {X : Type} [FinComplexSpace X] {γ : X →+ ComplexPoint A}
    (h : HolomorphicAt (atGeneric (O := ℂ) γ) 0) (f : A ⟶ B) [IsAdditive f] :
    HolomorphicAt (atGeneric (O := ℂ) (post γ f)) 0 := by
  rw [atGeneric_eq] at h ⊢
  exact h.comp_hom f.left

set_option maxHeartbeats 800000 in
def product : Uniformisation (A ⊗ B) (V × W) := by
  let := discrete_lattice_product u.lattice v.lattice
  let := full_lattice_product u.lattice v.lattice ℝ
  refine ⟨exponential u v,u.lattice.prod v.lattice,?_,?_,immersive u v,?_⟩
  · intro p
    obtain ⟨x,hx⟩ := u.surjective (p ≫ fst A B)
    obtain ⟨y,hy⟩ := v.surjective (p ≫ snd A B)
    refine ⟨(x,y),CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · exact (lift_fst _ _).trans hx
    · exact (lift_snd _ _).trans hy
  · intro z
    change z.1 ∈ u.lattice ∧ z.2 ∈ v.lattice ↔ lift (u.expMap z.1) (v.expMap z.2) = 0
    rw [u.eq_zero_iff,v.eq_zero_iff]
    constructor
    · rintro ⟨h,k⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [h,k]
    · intro h
      exact ⟨by simpa using congrArg (· ≫ fst A B) h,by simpa using congrArg (· ≫ snd A B) h⟩
  · intro X _ γ hγ
    obtain ⟨F,hF⟩ := u.universal _ (post_hol hγ (fst A B))
    obtain ⟨G,hG⟩ := v.universal _ (post_hol hγ (snd A B))
    refine ⟨F.prod G,fun z => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · exact (lift_fst _ _).trans (hF z)
    · exact (lift_snd _ _).trans (hG z)

end Colmez.Graph
