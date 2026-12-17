import ColmezArithmetic.SeparationWeilAppell
import ColmezArithmetic.SeparationWeilFace
import ColmezArithmetic.SeparationTripleReading

/-!
# The theorem of the cube from a single complex uniformization

For a line satisfying the parallelogram identity, an arbitrary
Appell–Humbert presentation cancels on the cube. The comparison on the
double cover descends the resulting trivialization over the integers.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
namespace WeilComparison
variable {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {D : RealComplexForm V} {χ : V → ℂ} {l m n : V} (x y z : V)

theorem cross_add : cross D (l+m) n (x+y) z = cross D l n x z * cross D m n y z := by
  simp only [cross,map_add,_root_.add_apply,Complex.ofReal_add,← Complex.exp_add]
  congr 1
  ring

theorem cube_factor (hD : IsAppellHumbert (L := Λ) D χ)
    (hl : l ∈ Λ) (hm : m ∈ Λ) (hn : n ∈ Λ) :
    automorphy D χ (l+m) (x+y) * automorphy D χ (l+n) (x+z) * automorphy D χ (m+n) (y+z) =
      automorphy D χ (l+m+n) (x+y+z) * automorphy D χ l x * automorphy D χ m y *
      automorphy D χ n z := by
  rw [factor_add _ _ hD (add_mem hl hm) hn,cross_add,factor_add _ _ hD hl hm,
    factor_add _ _ hD hl hn,factor_add _ _ hD hm hn]
  ring

end WeilComparison
namespace IntegralSection.Chart
open Refinement WeilComparison
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E)

    {I : Type} (L₀ : LineBundle B.A.left I)

attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number

set_option maxHeartbeats 1650000 in
theorem exists_appell_along (hc : C.Covers) (hp : L₀.picClass.ParallelogramLaw) :
    ∃ (F : AnalyticFrame (fun z => (C.e z).left) L₀)
      (D : RealComplexForm (TorusSpace E)) (χ : TorusSpace E → ℂ),
      F.Multiplier (realLattice E Unit) D χ ∧ IsAppellHumbert (L := realLattice E Unit) D χ := by
  let R := (C.marker B).trivial
  have he : R.β.comp R.κ = σ := (C.marker B).restricts
  let T := R.uniformOf R.β C he hc
  let p := (R.π R.β).left ≫ R.p.left
  have hp' : Pic.ParallelogramLaw (A := R.complexFibre R.β) (L₀.pull p).picClass := by
    rw [← Pic.pull_picClass,Pic.pull_comp]
    exact Change.symmetric (R.complexChange R.β) (Change.symmetric R.change hp)
  obtain ⟨F,D,χ,hF,hD⟩ := exists_appell_frame T.U _ hp'
  have hq (z : TorusSpace E) : (T.U.expMap z).left ≫ p = (C.e z).left := by
    have h := T.uniform z
    rw [atGeneric_eq,Category.assoc] at h
    exact h
  exact ⟨_,D,χ,AnalyticFrame.project_multiplier p hq F hF,hD⟩

variable {C L₀} (u : C.Face) (F : AnalyticFrame (fun z => (C.e z).left) L₀)

def Face.frame_along : AnalyticFrame (fun z => (tripleMap C.e z).left) (L₀.pull u.g.left) :=
  F.face _ u.m (fun z => congrArg Over.Hom.left (u.lift z))

theorem Face.along_appell {D : RealComplexForm (TorusSpace E)} {χ : TorusSpace E → ℂ}
    (aut : F.Multiplier (realLattice E Unit) D χ) :
    (u.frame_along F).Transforms (triplePeriods (realLattice E Unit))
      (fun l z => automorphy D χ (u.m l) (u.m z)) :=
  F.transforms_face (a := automorphy D χ) _ u.m (fun z => congrArg Over.Hom.left (u.lift z))
    u.periods aut

theorem Face.constant_along : ((Face.nil C).frame_along F).Transforms
    (triplePeriods (realLattice E Unit)) (fun _ _ => 1) := by
  intro l _ z i _
  exact (one_mul _).symm

variable (C L₀)

set_option maxHeartbeats 1700000 in
theorem cube_periodic (hc : C.Covers) (hp : L₀.picClass.ParallelogramLaw) :
    ∃ G : AnalyticFrame (fun z => (tripleMap C.e z).left) (cubeLine L₀),
      G.Transforms (triplePeriods (realLattice E Unit)) (fun _ _ => 1) := by
  obtain ⟨F,D,χ,hF,hD⟩ := C.exists_appell_along L₀ hc hp
  let x := Face.x C
  let y := Face.y C
  let z := Face.z C
  have m (w : C.Face) := w.along_appell F hF
  have u := (((m (x.plus y)).mul (m (x.plus z))).mul (m (y.plus z))).mul (Face.constant_along F)
  have v := (((m ((x.plus y).plus z)).mul (m x)).mul (m y)).mul (m z)
  refine ⟨_,u.quotient v ?_ ?_⟩
  · intro l hl w
    rw [mul_one]
    exact cube_factor _ _ _ hD (hl 0) (hl 1) (hl 2)
  · intro l hl w
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (WeilComparison.factor_ne _ hD (add_mem (add_mem (hl 0) (hl 1)) (hl 2)))
      (WeilComparison.factor_ne _ hD (hl 0))) (WeilComparison.factor_ne _ hD (hl 1)))
      (WeilComparison.factor_ne _ hD (hl 2))

set_option maxHeartbeats 1500000 in
theorem cube_of_parallelogram (hc : C.Covers) (hp : L₀.picClass.ParallelogramLaw) :
    (cubeLine L₀).picClass = 0 := by
  obtain ⟨G,hG⟩ := C.cube_periodic L₀ hc hp
  refine trivial_of_periods (smooth_prod B.sm (smooth_prod B.sm B.sm))
    (tripleMap C.e) (triple_ker _ C.kernel) (triple_onto _ C.onto) (triple_hol C.e hc.1)
    _ G ?_ (cube_origin _) (cube_pull _ hp)
  intro z w i he hi
  have hl : w-z ∈ triplePeriods (realLattice E Unit) := by
    rw [← triple_ker _ C.kernel,map_sub,he,sub_self]
  have hb := hG _ hl z i hi
  rw [show z+(w-z)=w by abel,one_mul] at hb
  exact hb.symm

end IntegralSection.Chart
end Colmez.Vacuum
