import ColmezArithmetic.SeparationSignRecover
import Lib.Shimura.Uniformisation.AppellHumbert

/-!
# Analytic frames from the algebraic parallelogram law

Extend the chart in the Appell–Humbert existence theorem to all indices
using the transition functions of the original algebraic line.
-/
noncomputable section
open New New.Variety New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat Filter Topology
open scoped Classical
namespace Colmez.Vacuum
variable {V : Type} [FinComplexSpace V] {I : Type}
    {A : Over (Spec (of ℂ))} [AddObj A] (U : Uniformisation A V)
    (L : LineBundle A.left I)

set_option maxHeartbeats 1250000 in
theorem exists_appell_frame (hp : L.picClass.ParallelogramLaw) :
    ∃ (F : AnalyticFrame (fun z => (U.expMap z).left) L)
      (B : RealComplexForm V) (χ : V → ℂ),
      F.Multiplier U.lattice B χ ∧ IsAppellHumbert (L := U.lattice) B χ := by
  obtain ⟨J,v,B,χ,hJ,hv,han,hper,hB⟩ := U.exists_appellHumbert_chart L hp
  let t (z : V) (i : I) := v z * L.transition (J (U.expMap z)) i (of ℂ) (U.expMap z).left
  have tr (z : V) (i j : I) (hi : LandsIn (U.expMap z).left (L.opens i))
      (hj : LandsIn (U.expMap z).left (L.opens j)) :
      t z i * L.transition i j (of ℂ) (U.expMap z).left = t z j := by
    unfold t
    rw [mul_assoc,L.transition_trans _ _ _ _ _ (hJ _) hi hj]
  have an (z : V) (i : I) (hi : LandsIn (U.expMap z).left (L.opens i)) :
      AnalyticAt ℂ (fun w => t w i) z := by
    have hol := (U.immersive z).1
    rw [atGeneric_eq] at hol
    obtain ⟨near,hd⟩ := hol (L.regular (J (U.expMap z)) i) (landsIn_inf.mpr ⟨hJ _,hi⟩)
    apply ((han z).mul hd).congr
    filter_upwards [near] with w hw
    exact tr _ _ _ (landsIn_inf.mp hw).1 (landsIn_inf.mp hw).2
  let F : AnalyticFrame (fun z => (U.expMap z).left) L :=
    ⟨t,fun z i hi => mul_ne_zero (hv _) (L.isUnit_transition (hJ _) hi).ne_zero,an,tr⟩
  refine ⟨F,B,χ,?_,hB⟩
  intro l hl z i _
  change t (z+l) i = _ * t z i
  unfold t
  rw [hper _ hl,map_add,(U.eq_zero_iff _).mp hl,add_zero,mul_assoc]

end Colmez.Vacuum
