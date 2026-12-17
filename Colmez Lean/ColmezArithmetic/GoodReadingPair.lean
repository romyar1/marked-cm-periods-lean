import ColmezArithmetic.GoodReadingRegular
import ColmezArithmetic.GoodReadingTriple
import Lib.Shimura.Uniformisation.HolomorphicPair

/-!
# Taylor points commute with fibre products
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open scoped MonoidalCategory

variable {I : Type} [Fintype I] {B : CommRingCat} {A D : Over (Spec B)}
    {b : B ⟶ of ℂ}

private theorem joint {X : Scheme.{0}} {u v : X ⟶ (A ⊗ D).left}
    (hf : u ≫ (fst A D).left = v ≫ (fst A D).left)
    (hg : u ≫ (snd A D).left = v ≫ (snd A D).left) : u = v := by
  let T := Over.mk (u ≫ (A ⊗ D).hom)
  let r : T ⟶ A ⊗ D := Over.homMk u rfl
  have h : v ≫ (A ⊗ D).hom = u ≫ (A ⊗ D).hom := by
    rw [← Over.w (fst A D),← Category.assoc,← hf,Category.assoc]
  let s : T ⟶ A ⊗ D := Over.homMk v h
  have he : r = s := by
    apply CartesianMonoidalCategory.hom_ext
    · exact Over.OverMorphism.ext hf
    · exact Over.OverMorphism.ext hg
  exact congrArg (fun f => f.left) he

private theorem left_fst {T : Over (Spec B)} (x : T ⟶ A) (y : T ⟶ D) :
    (lift x y).left ≫ (fst A D).left = x.left :=
  congrArg CommaMorphism.left (lift_fst x y)

private theorem left_snd {T : Over (Spec B)} (x : T ⟶ A) (y : T ⟶ D) :
    (lift x y).left ≫ (snd A D).left = y.left :=
  congrArg CommaMorphism.left (lift_snd x y)

theorem TaylorPoint.pair {q : disc b I ⟶ A} {r : disc b I ⟶ D}
    {x : (I → ℂ) → (Over.mk (Spec.map b) ⟶ A)} {y : (I → ℂ) → (Over.mk (Spec.map b) ⟶ D)}
    (hx : TaylorPoint q.left (fun w => (x w).left))
    (hy : TaylorPoint r.left (fun w => (y w).left)) :
    TaylorPoint (lift q r).left (fun w => (lift (x w) (y w)).left) := by
  have hh := HolomorphicAt.pair_over_spec (φ := x) (ψ := y) hx.hol hy.hol
  refine ⟨hh,fun v => ?_⟩
  have hh' : HolomorphicAt (fun w => (lift (x w) (y w)).left) ((0 : ℂ) • v) := by
    simpa using hh
  obtain ⟨t,ht⟩ := exists_taylorArc (hh'.comp (g := fun z : ℂ => z • v)
    (analyticAt_id.smul analyticAt_const))
  suffices h : specMap (rayMap v) ≫ (lift q r).left = t by rwa [h]
  apply joint
  · have h := ht.comp (fst A D).left
    simp only [left_fst] at h
    rw [Category.assoc,left_fst]
    exact (hx.along v).unique h
  · have h := ht.comp (snd A D).left
    simp only [left_snd] at h
    rw [Category.assoc,left_snd]
    exact (hy.along v).unique h

end Colmez.Local.FrameReading
