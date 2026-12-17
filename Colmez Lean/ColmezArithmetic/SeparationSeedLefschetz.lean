import ColmezArithmetic.SeparationSeedTranslate
import ColmezArithmetic.SeparationSeedUniform
import ColmezArithmetic.SeparationSeedSigned

/-!
# The doubled line is generated on each complex fibre

The section is nonzero on a dense open of the covering space.
For each z choose y avoiding its zeros at both z + y and z − y.
The parallelogram law gives generation of twice the class.
Its square is the doubled pullback.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open Filter Topology
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} {R : M.Extension} {e : R.k →+* ℂ} {K : H.Chart τ F}

theorem opposing (h : K.Signed) (z : TorusSpace F) :
    ∃ y, K.read H.S (z + y) ≠ 0 ∧ K.read H.S (z - y) ≠ 0 := by
  obtain ⟨u,hu⟩ := (K.often_nonzero h 0).exists
  let v := z + (z-u)
  have hc : Continuous (fun w => K.read H.S (z + (z - w))) :=
    h.1.differentiable.continuous.comp (continuous_const.add (continuous_const.sub continuous_id))
  have hn : K.read H.S (z + (z - v)) ≠ 0 := by
    rw [show z + (z - v) = u by unfold v; abel]
    exact hu
  obtain ⟨w,hw,hw'⟩ := ((K.often_nonzero h v).and_eventually
    (hc.continuousAt.eventually_ne hn)).exists
  exact ⟨z-w,hw',by rwa [sub_sub_cancel]⟩

namespace Marker.Extension
variable (R : M.Extension) (e : R.k →+* ℂ)

abbrev projectOne : (R.complexFibre e).left ⟶ B.A.left := (R.π e).left ≫ R.p.left
abbrev firstLine : LineBundle (R.complexFibre e).left H.I := H.bundle.pull (R.projectOne e)

lemma par (h : R.polarization.ParallelogramLaw) :
    (R.firstLine e).picClass.ParallelogramLaw := by
  have he : (R.firstLine e).picClass = R.polarization.pull (R.π e).left := by
    rw [polarization,← Pic.pull_comp]
    rfl
  rw [he]
  exact Change.symmetric (R.complexChange e) h

lemma line_class (h : R.polarization.ParallelogramLaw) :
    (R.line.pull (R.π e).left).picClass = (2 : ℕ)^2 • (R.firstLine e).picClass := by
  have hl : R.line.picClass = R.polarization.pull ((2 : ℕ) • 𝟙 R.A).left := by
    rw [polarization,← Pic.pull_comp]
    rfl
  rw [← Pic.pull_picClass,hl,pull_nsmul_eq_sq_smul h,map_nsmul,polarization,← Pic.pull_comp]
  rfl

namespace Uniform
variable {R e} (T : R.Uniform e K)

theorem value (z : TorusSpace F) (hz : K.read H.S z ≠ 0) :
    LandsIn (atGeneric T.U.expMap z) ((R.firstLine e).opens (K.index z)) ∧
      (H.S.val (K.index z)).pull (R.projectOne e) (of ℂ) (atGeneric T.U.expMap z) ≠ 0 := by
  have h₀ : atGeneric T.U.expMap z ≫ R.projectOne e = (K.e z).left := by
    rw [projectOne,← Category.assoc]
    exact T.uniform z
  refine ⟨landsIn_preimage.mpr (by rw [h₀]; exact K.inside z),?_⟩
  rw [PointFn.pull,h₀]
  exact right_ne_zero_of_mul hz

include T in
set_option maxHeartbeats 1200000 in
theorem generated (h : R.polarization.ParallelogramLaw) (hs : K.Signed) :
    R.Generated e := by
  change GeneratedPic (R.complexFibre e) (R.line.pull (R.π e).left).picClass
  rw [R.line_class e h,sq,mul_smul]
  apply GeneratedPic.twice
  apply generated_by_translates T.U (R.par e h) (H.S.property.1.pull (R.projectOne e))
  intro z
  obtain ⟨y,hy,hy'⟩ := opposing hs z
  have hp := T.value (z + y) hy
  have hm := T.value (z - y) hy'
  exact ⟨y,K.index (z+y),K.index (z-y),hp.1,hm.1,hp.2,hm.2⟩

end Uniform
end Marker.Extension
end Colmez.Vacuum.IntegralSection.Chart
