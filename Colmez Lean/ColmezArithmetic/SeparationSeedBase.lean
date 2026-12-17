import ColmezArithmetic.SeparationSeedField

/-!
# The canonical doubled line

Over a field of definition of the first division point take the
base change of the original abelian scheme. The line, its section
and the inversion lift all come from the integral line by pullback.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
  PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} (R : M.Extension)

abbrev A := (Over.pullback R.base).obj B.A

abbrev p : (Over.map R.base).obj R.A ⟶ B.A := (Over.mapPullbackAdj R.base).counit B.A

abbrev change := isGroupBaseChange_counit (O := ℤ) (A := B.A) R.base

abbrev z : 𝟙_ (Over (Spec (of R.k))) ⟶ R.A :=
  R.change.pointEquiv.symm (Over.homMk R.point (by simpa using R.point_base))

theorem z_projection : R.z.left ≫ R.p.left = R.point := by
  let x : (Over.map R.base).obj (𝟙_ (Over (Spec (of R.k)))) ⟶ B.A :=
    Over.homMk R.point (by simpa using R.point_base)
  exact congrArg CommaMorphism.left (R.change.pointEquiv.apply_symm_apply x)

abbrev doubled := ((2 : ℕ) • 𝟙 R.A).left ≫ R.p.left

abbrev line := H.bundle.pull R.doubled

abbrev polarization : Pic R.A.left := H.bundle.picClass.pull R.p.left

lemma doubled_base : R.doubled ≫ B.A.hom = R.A.hom ≫
    specMap (R.κ.comp (algebraMap (𝓞 L) L)) := by
  rw [doubled,Category.assoc,R.change.isPullback.w,← Category.assoc,Over.w,base,
    ← Spec.map_comp]
  rfl

def sectionPull : R.line.H0 R.k :=
  pullSections (f := R.doubled) (R.κ.comp (algebraMap (𝓞 L) L)) R.doubled_base rfl H.S

theorem sectionPull_value (i : H.I) (t : Spec (of ℂ) ⟶ R.A.left) :
    R.sectionPull.val i (of ℂ) t = H.S.val i (of ℂ) (t ≫ R.doubled) := rfl

variable (h : R.polarization.ParallelogramLaw)

include h in
theorem inversion : ∃ J : Equiv.Perm (R.line.H0 R.k),
    IsSectionLift R.line R.line (-𝟙 R.A).left J := by
  let _ := IsAbelianScheme.isIntegral_over_field R.A
  apply permutation_of_symmetric
  have he : R.line.picClass = R.polarization.pull ((2 : ℕ) • 𝟙 R.A).left := by
    rw [polarization,← Pic.pull_comp]
    rfl
  rw [he,pull_nsmul_eq_sq_smul h,map_nsmul,inversion_symmetric h]

abbrev power : PowerBase 1 where
  k := R.k
  A := R.A
  integral := IsAbelianScheme.isIntegral_over_field _
  I := H.I
  L := R.line
  pulled := by
    refine ⟨H.I,H.bundle.pull R.p.left,h,?_⟩
    rw [Nat.mul_one,← LineBundle.pull_comp]
  J := (R.inversion h).choose

theorem power_lift : IsSectionLift (R.power h).L (R.power h).L
    (-𝟙 (R.power h).A).left (R.power h).J := (R.inversion h).choose_spec

theorem power_class : (R.power h).L.picClass =
    R.polarization.pull ((2 * 1 : ℕ) • 𝟙 (R.power h).A).left := by
  change R.line.picClass = R.polarization.pull ((2 * 1 : ℕ) • 𝟙 R.A).left
  rw [polarization,← Pic.pull_comp,Nat.mul_one]
  rfl

end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
