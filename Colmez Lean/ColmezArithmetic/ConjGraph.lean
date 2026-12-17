/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugateSignedLine.lean, lines 13–34, and PhysicalTraceOneSquare.lean, lines 142–146,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationRefineDouble
import New.Derivatives.Vacuum.CubicalFrameRoot
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# The trace-one graph and the sign modulo two
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open CategoryTheory.MonoidalCategory New.ThetaTori
open Colmez.Vacuum.Refinement
set_option maxHeartbeats 1500000

/-- The graph characteristic depends only on the trace-one operator modulo two
on the integral period lattice. -/
theorem canonicalMultiplier_congr {E : Type} [Field E] [CMType E] [WeilData E]
    {a b : 𝓞 E} (h : (2 : 𝓞 E) ∣ a-(1-b)) {l : InfinitePlace E × Unit → ℂ} (hl : l ∈ realLattice E Unit) :
    canonicalMultiplier (fockForm _) (cmActionFock E Unit a) l =
      canonicalMultiplier (fockForm _) (cmActionFock E Unit b) l := by
  obtain ⟨d,hd⟩ := h
  let F := cmActionFock E Unit
  let H := fockForm (InfinitePlace E × Unit)
  have herm := isHermitianAction_realLattice E Unit
  obtain ⟨n,hn⟩ := herm.riemannForm_integral _ (herm.map_mem (d-b) l hl) l hl
  have ha : a = 1 + (b + ((d-b)+(d-b))) := by rw [two_mul] at hd; linear_combination hd
  have move : F a l = l + (F b l + (F (d-b) l + F (d-b) l)) := by rw [ha]; simp [F]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n, ?_⟩
  change (Real.pi : ℂ) * Complex.I * (H.riemannForm (F a l) l : ℝ) =
    _ + n * (2 * Real.pi * Complex.I)
  rw [move]
  simp only [map_add,LinearMap.add_apply,Complex.ofReal_add,riemannForm_self,Complex.ofReal_zero]
  change (H.riemannForm (F (d-b) l) l : ℝ) = n at hn
  rw [hn, Complex.ofReal_intCast]
  ring


variable {K : Type} [Field K] {M : CubicalFibreModel (Spec (of (𝓞 K)))}

private theorem origin (M : CubicalFibreModel (Spec (of (𝓞 K))))
    (T : Over (Spec (of (𝓞 K)))) : M.line.picClass.atPoint (0 : T ⟶ M.group) = 0 := by
  let z : 𝟙_ _ ⟶ M.group := 0
  have hz : M.line.picClass.pull z.left = 0 := by
    have unit : (LineBundle.one : LineBundle (Spec (of (𝓞 K))) Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    exact (LineBundle.picClass_eq_iff.mpr ⟨_, M.rigidified.mul unit.inv⟩).trans LineBundle.picClass_one
  let f : T ⟶ 𝟙_ _ := Over.homMk T.hom (by simp)
  have h : (0 : T ⟶ M.group) = f ≫ z := (comp_zero _).symm
  rw [Pic.atPoint,h,Over.comp_left,Pic.pull_comp,hz,map_zero]

/-- Pull an integral characteristic graph through the canonical complex projection. -/
theorem fibre_graph {R : Type} [Ring R] [ModuleObj R M.group] {a : R}
    (graph : (ratio M.line a).picClass = 0) (η : K →+* ℂ) :
    let A := (Over.pullback (complexBase η)).obj M.group
    let L : LineBundle A.left M.chart := M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
    L.picClass + L.picClass + L.picClass.pull (a • 𝟙 A).left =
      L.picClass.pull (𝟙 A + a • 𝟙 A).left := by
  intro A L
  let p : (Over.map (complexBase η)).obj A ⟶ M.group := (Over.mapPullbackAdj (complexBase η)).counit.app M.group
  let H := isGroupBaseChange_counit (A := M.group) (O := R) (complexBase η)
  have h : gap M.line.picClass a p = 0 := by rw [← ratio_at,graph,map_zero]
  rw [gap,origin,add_zero,add_zero,sub_eq_zero] at h
  have hb : (a • 𝟙 A).left ≫ p.left = (a • p).left := by
    have he : H.pointEquiv (𝟙 A) = p := by simp [IsGroupBaseChange.pointEquiv_apply,p,A]
    have hg : H.pointEquiv (a • 𝟙 A) = a • p := by rw [map_smul,he]
    exact congrArg (fun z => z.left) hg
  have hc : (𝟙 A + a • 𝟙 A).left ≫ p.left = (p + a • p).left := by
    have he : H.pointEquiv (𝟙 A) = p := by simp [IsGroupBaseChange.pointEquiv_apply,p,A]
    have hc : H.pointEquiv (𝟙 A + a • 𝟙 A) = p + a • p := by rw [map_add,map_smul,he]
    exact congrArg (fun z => z.left) hc
  let π : A.left ⟶ M.group.left := p.left
  have eL : L.picClass = M.line.picClass.pull π := rfl
  rw [eL, ← Pic.pull_comp, ← Pic.pull_comp]
  change _ ≫ π = _ at hb
  change _ ≫ π = _ at hc
  rw [hb,hc]
  exact h.symm

end Colmez.Vacuum.IdealPeriods
