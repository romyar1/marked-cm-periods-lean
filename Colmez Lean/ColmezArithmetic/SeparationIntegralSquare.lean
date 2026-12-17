/-
The universal pair argument adapts Axiom Math c578e9b1, Apache-2.0,
New/Derivatives/Vacuum/MarkedStageEtalePresentation.lean lines 38–68.
The same descent works for the symmetric polarization identity.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationIntegralAction
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness

/-!
# Testing polarization identities on one complex fibre

A natural two-variable difference of Picard classes is determined on
the universal square. If it vanishes at zero, Dedekind-base uniqueness
detects it on a single complex fibre. No cubical structure is required
for this descent.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Change
variable {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    {A : Over (Spec (of R))} [IsAbelianScheme A] (j : R →+* k) (hj : Function.Injective j)

include hj in
theorem square
    (d : ∀ ⦃T : Over (Spec (of R))⦄, (T ⟶ A) → (T ⟶ A) → Pic T.left)
    (natural : ∀ ⦃B U : Over (Spec (of R))⦄ (v w : B ⟶ A) (f : U ⟶ B),
      (d v w).pull f.left = d (f ≫ v) (f ≫ w))
    (zero : d (0 : 𝟙_ (Over (Spec (of R))) ⟶ A) 0 = 0)
    (fibre : ∀ ⦃T : Over (Spec (of k))⦄ (v w : (Over.map (specMap j)).obj T ⟶ A), d v w = 0)
    {T : Over (Spec (of R))} (x y : T ⟶ A) : d x y = 0 := by
  let W := A ⊗ A
  let D := d (fst A A) (snd A A)
  have rigid : D.pull (0 : 𝟙_ (Over (Spec (of R))) ⟶ W).left = 0 := by
    rw [natural,AddMonObj.zero_comp,AddMonObj.zero_comp]
    exact zero
  let p := (Over.mapPullbackAdj (specMap j)).counit.app W
  have hp : D.pull p.left = 0 := by rw [natural]; exact fibre _ _
  have vanish : D = 0 := Pic.eq_zero_of_pull_abelian_fibre_eq_zero j hj W
    (IsPullback.of_hasPullback W.hom (specMap j)) rigid hp
  have down := congrArg (fun v : Pic W.left => v.pull (lift x y).left) vanish
  simpa only [D,natural,lift_fst,lift_snd,map_zero] using down

abbrev fibre := (Over.pullback (specMap j)).obj A

abbrev fibreClass (c : Pic A.left) : Pic (fibre (A := A) j).left :=
  c.pull ((Over.mapPullbackAdj (specMap j)).counit.app A).left

include hj in
theorem symmetric_of_fibre {c : Pic A.left} (h : (fibreClass j c).ParallelogramLaw) :
    c.ParallelogramLaw := by
  let d ⦃B : Over (Spec (of R))⦄ (v w : B ⟶ A) :=
    c.atPoint (v + w) + c.atPoint (v - w) + 2 • c.atPoint (0 : B ⟶ A) -
      2 • (c.atPoint v + c.atPoint w)
  intro T x y
  apply sub_eq_zero.mp
  refine square j hj d ?_ ?_ ?_ x y
  · intro B U v w f
    simp only [d,Pic.atPoint,map_sub,map_add,map_nsmul,← Pic.pull_comp,
      ← Over.comp_left,comp_add,AddGrpObj.comp_sub,comp_zero]
  · simp only [d,add_zero,two_smul,sub_self]
  · intro B v w
    let g := isGroupBaseChange_counit (O := ℤ) (A := A) (specMap j)
    have hs := h (g.pointEquiv.symm v) (g.pointEquiv.symm w)
    simp only [fibreClass,atPoint g,map_add,map_sub,map_zero,LinearEquiv.apply_symm_apply] at hs
    exact sub_eq_zero.mpr hs

include hj in
theorem adjoint_of_fibre {O : Type} [Ring O] [ModuleObj O A] {c : Pic A.left} (a b : O)
    (h : ∀ ⦃T : Over (Spec (of k))⦄ (v w : T ⟶ fibre (A := A) j),
      (fibreClass j c).pairing (a • v) w = (fibreClass j c).pairing v (b • w))
    {T : Over (Spec (of R))} (x y : T ⟶ A) :
    c.pairing (a • x) y = c.pairing x (b • y) := by
  let d ⦃B : Over (Spec (of R))⦄ (v w : B ⟶ A) := c.pairing (a • v) w - c.pairing v (b • w)
  apply sub_eq_zero.mp
  refine square j hj d ?_ ?_ ?_ x y
  · intro B U v w f
    simp only [d,Pic.pairing,Pic.atPoint,map_sub,map_add,← Pic.pull_comp,
      ← Over.comp_left,comp_add,comp_zero,ModuleObj.comp_smul]
  · simp only [d,smul_zero,sub_self]
  · intro B v w
    let g := isGroupBaseChange_counit (O := O) (A := A) (specMap j)
    have hs := h (g.pointEquiv.symm v) (g.pointEquiv.symm w)
    simp only [fibreClass,pairing g,map_smul,LinearEquiv.apply_symm_apply] at hs
    exact sub_eq_zero.mpr hs

end Colmez.Vacuum.Change
