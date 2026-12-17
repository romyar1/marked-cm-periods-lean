/-
The comparison isomorphism with projections is adapted from Axiom Math,
Lib/Shimura/AbelianScheme/GlobalGoodReduction.lean, lines 2103–2124,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.BostBaseChange

/-!
# Descend an embedding of a specified power of a marked line
-/

noncomputable section
namespace Colmez.Vacuum.SignedPower

open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.CartesianMonoidalCategory
open scoped Classical

set_option maxHeartbeats 1300000

/-- The base-change isomorphism, including its compatibility with the projections. -/
theorem change_iso {S U : Scheme.{0}} {R : Type} [Ring R] {f : U ⟶ S}
    {A : Over S} [AddObj A] [ModuleObj R A]
    {X Y : Over U} [AddObj X] [AddObj Y] [ModuleObj R X] [ModuleObj R Y]
    {π : (Over.map f).obj X ⟶ A} {ρ : (Over.map f).obj Y ⟶ A}
    (hX : IsGroupBaseChange (R := R) f π) (hY : IsGroupBaseChange (R := R) f ρ) :
    ∃ j : X ≅ Y, IsLinear (R := R) j.hom ∧ j.hom.left ≫ ρ.left = π.left := by
  have : IsLinear (R := R) (𝟙 A) := ⟨fun _ ↦ by simp⟩
  obtain ⟨v,comm,hv,_⟩ := hX.exists_hom_baseChange hY (𝟙 _) (𝟙 A)
  have natural {T : Over U} (x : T ⟶ X) : hY.pointEquiv (x ≫ v) = hX.pointEquiv x := by
    simpa using comm x
  let inv : Y ⟶ X := hX.pointEquiv.symm (hY.pointEquiv (𝟙 Y))
  have right : inv ≫ v = 𝟙 Y := hY.pointEquiv.injective (by simp [natural, inv])
  have left : v ≫ inv = 𝟙 X := by
    apply hX.pointEquiv.injective
    rw [← natural, ← natural, Category.assoc, right, Category.comp_id, Category.id_comp]
  refine ⟨⟨v,inv,left,right⟩,hv,?_⟩
  have eq := congrArg (fun z => z.left) (natural (𝟙 X))
  simpa [IsGroupBaseChange.pointEquiv_apply] using eq

/-- Transport the embedding of a power of the marked class itself. -/
theorem descend {S : Scheme.{0}} {R : Type} [Ring R]
    {A : Over S} [IsAbelianScheme A] [ModuleObj R A]
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj R Q]
    {b : Spec (of ℂ) ⟶ S} {p : (Over.map b).obj Q ⟶ A}
    (h : IsGroupBaseChange (R := R) b p)
    {I J : Type} {L : LineBundle A.left I} [Finite J] {N : LineBundle Q.left J}
    (emb : N.IsProjEmbedding Q.hom) (par : N.picClass.ParallelogramLaw)
    {d : ℕ} (cls : N.picClass = d • (L.pull p.left).picClass) :
    let X := (Over.pullback b).obj A
    let π := ((Over.mapPullbackAdj b).counit.app A).left
    ∃ B : LineBundle X.left J, B.IsProjEmbedding X.hom ∧ B.picClass.ParallelogramLaw ∧
      B.picClass = d • (L.pull π).picClass := by
  intro X π
  obtain ⟨i, hi, fac⟩ := change_iso (isGroupBaseChange_counit (A := A) (O := R) b) h
  let := hi.toIsAddMonHom
  refine ⟨N.pull i.hom.left,?_,?_,?_⟩
  · simpa only [Over.w] using emb.comp i.hom.left
  · rw [← Pic.pull_picClass]
    intro T x y
    simp only [Pic.atPoint,← Pic.pull_comp,← Over.comp_left,AddMonObj.add_comp,
      AddGrpObj.sub_comp,AddMonObj.zero_comp]
    exact par (x ≫ i.hom) (y ≫ i.hom)
  · rw [← Pic.pull_picClass,cls,map_nsmul,Pic.pull_picClass,← LineBundle.pull_comp,fac]

end Colmez.Vacuum.SignedPower
