import ColmezArithmetic.GoodReadingBlocks

/-!
# Matched points of the threefold product
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint CartesianMonoidalCategory
open scoped MonoidalCategory

private theorem lift_equal {S Z : Scheme.{0}} {A C D E : Over S}
    {u : Z ⟶ D.left} {v : Z ⟶ E.left}
    {f : D ⟶ A} {f' : E ⟶ A} {g : D ⟶ C} {g' : E ⟶ C}
    (hf : u ≫ f.left = v ≫ f'.left) (hg : u ≫ g.left = v ≫ g'.left) :
    u ≫ (lift f g).left = v ≫ (lift f' g').left := by
  let W := Over.mk (u ≫ D.hom)
  let r : W ⟶ D := Over.homMk u rfl
  have h : v ≫ E.hom = u ≫ D.hom := by
    rw [← Over.w f',← Category.assoc,← hf,Category.assoc,Over.w f]
  let s : W ⟶ E := Over.homMk v h
  have h₁ : r ≫ f = s ≫ f' := Over.OverMorphism.ext hf
  have h₂ : r ≫ g = s ≫ g' := Over.OverMorphism.ext hg
  have he : r ≫ lift f g = s ≫ lift f' g' := by
    ext <;> simp [h₁,h₂]
  exact congrArg (fun l => l.left) he

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {R : Type} [CommRing R] {B : CommRingCat} {A : Over (Spec B)} {b : B ⟶ of R}

def copyPoint (q : disc b I ⟶ A) (k : Fin 3) : disc b (Triple I) ⟶ A :=
  SeriesPoint.change b (block k) (fun _ => by simp [block]) ≫ q

def three (q : disc b I ⟶ A) : disc b (Triple I) ⟶ A ⊗ (A ⊗ A) :=
  lift (copyPoint q 0) (lift (copyPoint q 1) (copyPoint q 2))

variable {u : T → MvPowerSeries I ℂ_[p]} {hu : ∀ i, (u i).constantCoeff = 0}
    {ξ : ℂ →+* ℂ_[p]} {c : B ⟶ of ℂ} {d : B ⟶ of (valRingCp p)}
    {q : disc c I ⟶ A} {t : disc d T ⟶ A}

theorem Matched.threefold (h : Matched hu ξ q.left t.left) :
    Matched (triple_zero hu) ξ (three q).left (three t).left := by
  have hh (k : Fin 3) : Matched (triple_zero hu) ξ (copyPoint q k).left (copyPoint t k).left :=
    h.block k
  exact lift_equal (f := copyPoint q 0) (f' := copyPoint t 0)
    (g := lift (copyPoint q 1) (copyPoint q 2)) (g' := lift (copyPoint t 1) (copyPoint t 2))
    (hh 0) (lift_equal (f := copyPoint q 1) (f' := copyPoint t 1)
      (g := copyPoint q 2) (g' := copyPoint t 2) (hh 1) (hh 2))

end Colmez.Local.FrameReading
