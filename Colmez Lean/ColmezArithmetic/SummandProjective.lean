import ColmezArithmetic.GraphFibre
import New.Derivatives.Vacuum.ClosedSubgroupOfPoints

/-!
# Projective systems on a split abelian subscheme

On the complex fibre the inclusion is a closed immersion because it is
a section of a separated map. Restrict the given projective system and
pull the parallelogram law back along the additive inclusion.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez.CMExponential
open Vacuum.Refinement

private theorem additive_pullback {S T : Scheme.{0}} (b : T ⟶ S) {X A : Over S}
    [AddObj X] [AddObj A] (ι : X ⟶ A) [IsAdditive ι] :
    IsAdditive ((Over.pullback b).map ι) := by
  let α := isGroupBaseChange_counit (O := ℤ) (A := X) b
  let β := isGroupBaseChange_counit (O := ℤ) (A := A) b
  let p : (Over.map b).obj ((Over.pullback b).obj X) ⟶ X := (Over.mapPullbackAdj b).counit.app X
  let q : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A := (Over.mapPullbackAdj b).counit.app A
  have h {U : Over T} (y : U ⟶ (Over.pullback b).obj X) :
      β.pointEquiv (y ≫ (Over.pullback b).map ι) = α.pointEquiv y ≫ ι := by
    change (Over.map b).map (y ≫ (Over.pullback b).map ι) ≫ q = ((Over.map b).map y ≫ p) ≫ ι
    have hh : (Over.map b).map ((Over.pullback b).map ι) ≫ q = p ≫ ι :=
      (Over.mapPullbackAdj b).counit.naturality ι
    rw [Functor.map_comp,Category.assoc,hh,Category.assoc]
  apply isAdditive_of_universal
  apply β.pointEquiv.injective
  rw [β.pointEquiv.map_add,h,h,h,α.pointEquiv.map_add,add_comp]

theorem Projective.retract {A X : Over (Spec (of ℂ))} [IsAbelianScheme A] [AddObj X]
    (h : Projective A) (j : X ⟶ A) (p : A ⟶ X) [IsAdditive j] (hp : j ≫ p = 𝟙 X) :
    Projective X := by
  have : IsSeparated (p.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated p.left := IsSeparated.of_comp p.left X.hom
  have : IsClosedImmersion (j.left ≫ p.left) := by
    rw [← Over.comp_left,hp,Over.id_left]
    infer_instance
  have : IsClosedImmersion j.left := IsClosedImmersion.of_comp j.left p.left
  obtain ⟨J,_,N,hn,hpar⟩ := h
  refine ⟨J,inferInstance,N.pull j.left,Over.w j ▸ hn.comp j.left,?_⟩
  rw [← Pic.pull_picClass]
  exact hpar.pull j

set_option maxHeartbeats 850000 in
theorem Projective.summand {L : Type} [Field L] {σ : L →+* ℂ}
    {A X : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [AddObj X]
    (h : Projective (fibre σ A)) (ι : X ⟶ A) (ρ : A ⟶ X) [IsAdditive ι]
    (hi : ι ≫ ρ = 𝟙 X) : Projective (fibre σ X) := by
  let F := Over.pullback (complexBase σ)
  have : IsAdditive (F.map ι) := additive_pullback _ ι
  exact h.retract (F.map ι) (F.map ρ) (by rw [← Functor.map_comp,hi,CategoryTheory.Functor.map_id])

end Colmez.CMExponential
