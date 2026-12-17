import ColmezArithmetic.SeparationTripleClass
import ColmezArithmetic.SeparationTripleConstant
import ColmezArithmetic.SeparationTripleDescent
import ColmezArithmetic.SeparationTripleFace

/-!
# Integral cube and Rosati comparisons on the period cover

The cubical line is trivialized algebraically via the double cover.
In either comparison a local frame may be chosen separately at every
place. The value of the algebraic comparison at zero appears explicitly.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    (hc : C.Covers) (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))

include hc aut

set_option maxHeartbeats 1500000 in
theorem cube_trivial (hp : H.bundle.picClass.ParallelogramLaw) :
    (cubeLine H.bundle).picClass = 0 := by
  obtain ⟨G,hG,_⟩ := C.cube_frame F aut
  refine trivial_of_periods (smooth_prod B.sm (smooth_prod B.sm B.sm))
    (tripleMap C.e) (triple_ker _ C.kernel) (triple_onto _ C.onto) (triple_hol C.e hc.1)
    _ G ?_ (cube_origin _) (cube_pull _ hp)
  intro z w i he hi
  have hl : w-z ∈ triplePeriods (realLattice E Unit) := by
    rw [← triple_ker _ C.kernel,map_sub,he,sub_self]
  have hb := hG _ hl z i hi
  rw [show z+(w-z)=w by abel,one_mul] at hb
  exact hb.symm

set_option maxHeartbeats 1500000 in
theorem cube_reading
    {u : (((H.I × H.I) × H.I) × H.I) × (((H.I × H.I) × H.I) × H.I) →
      PointFn (Triple B.A).left}
    (hu : (cubeLine H.bundle).IsFrame u) (i : H.I)
    (hi : LandsIn (C.e 0).left (H.bundle.opens i)) (z : Fin 3 → TorusSpace E)
    (hz : LandsIn (tripleMap C.e z).left ((cubeLine H.bundle).opens (cubeIndex i))) :
    u (cubeIndex i) (of ℂ) (tripleMap C.e 0).left *
      (F.value (z 0 + z 1 + z 2) i * F.value (z 0) i * F.value (z 1) i * F.value (z 2) i) =
    u (cubeIndex i) (of ℂ) (tripleMap C.e z).left *
      (F.value (z 0 + z 1) i * F.value (z 0 + z 2) i * F.value (z 1 + z 2) i * F.value 0 i) := by
  obtain ⟨G,hG,hval⟩ := C.cube_frame F aut
  refine Refinement.normalized (tripleMap C.e) (triple_ker _ C.kernel) (triple_hol C.e hc.1)
    _ G hu hG _ ?_ z hz
    (fun w => F.value (w 0+w 1+w 2) i * F.value (w 0) i * F.value (w 1) i * F.value (w 2) i)
    (fun w => F.value (w 0+w 1) i * F.value (w 0+w 2) i * F.value (w 1+w 2) i * F.value 0 i)
    (fun w => hval w i) ?_
  · rw [map_zero] at hi ⊢
    exact cube_zero _ hi
  · simp

set_option maxHeartbeats 1500000 in
theorem rosati_reading [ModuleObj (𝓞 E) B.A] (act : C.Equivariant) (a : 𝓞 E)
    {u : ((H.I × H.I) × H.I) × ((H.I × H.I) × H.I) → PointFn (Triple B.A).left}
    (hu : (rosatiLine H.bundle a (star a)).IsFrame u) (i : H.I)
    (hi : LandsIn (C.e 0).left (H.bundle.opens i)) (z : Fin 3 → TorusSpace E)
    (hz : LandsIn (tripleMap C.e z).left
      ((rosatiLine H.bundle a (star a)).opens (rosatiIndex i))) :
    u (rosatiIndex i) (of ℂ) (tripleMap C.e 0).left *
      (F.value (diagonal a (z 0) + z 1) i * F.value (z 0) i * F.value (diagonal (star a) (z 1)) i) =
    u (rosatiIndex i) (of ℂ) (tripleMap C.e z).left *
      (F.value (z 0 + diagonal (star a) (z 1)) i * F.value (diagonal a (z 0)) i * F.value (z 1) i) := by
  obtain ⟨G,hG,hval⟩ := C.rosati_frame act F aut a
  refine Refinement.normalized (tripleMap C.e) (triple_ker _ C.kernel) (triple_hol C.e hc.1)
    _ G hu hG _ ?_ z hz
    (fun w => F.value (diagonal a (w 0) + w 1) i * F.value (w 0) i *
      F.value (diagonal (star a) (w 1)) i)
    (fun w => F.value (w 0 + diagonal (star a) (w 1)) i * F.value (diagonal a (w 0)) i *
      F.value (w 1) i)
    (fun w => hval w i) ?_
  · rw [map_zero] at hi ⊢
    exact rosati_zero _ a (star a) hi
  · simp

end Colmez.Vacuum.IntegralSection.Chart
