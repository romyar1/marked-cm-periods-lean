import ColmezArithmetic.SeparationTripleFace
import ColmezArithmetic.SeparationTripleClass
import ColmezArithmetic.SeparationWeilFactor

/-!
# The two multiplication maps on the Poincaré pairing

The comparison is defined over the ring of integers. In its analytic
presentation the factor is trivial for every Appell–Humbert form, even
before identifying the form associated to a conjugate polarization.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
open Refinement
namespace WeilComparison
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type} (L : LineBundle A.left I) (N : ℕ)

abbrev commLine := rosatiLine L (N : ℤ) (N : ℤ)
abbrev commIndex (i j k : I) := (((i,k),j),((j,i),k))

theorem comm_class (hp : L.picClass.ParallelogramLaw) : (commLine L N).picClass = 0 := by
  refine rosati_class L _ _ ?_
  rw [natCast_zsmul,natCast_zsmul,hp.pairing_nsmul_left,pairing_comm _ (N • second A),
    hp.pairing_nsmul_left,pairing_comm]

end WeilComparison
namespace IntegralSection.Chart
open WeilComparison
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    {C : H.Chart σ E} (N : ℕ)

def Face.times (u : C.Face) : C.Face where
  g := (N : ℤ) • u.g
  m := N • u.m
  lift w := by rw [natCast_zsmul,AddMonObj.comp_nsmul,u.lift,_root_.smul_apply,map_nsmul]
  periods _ hl := nsmul_mem (u.periods _ hl) N

variable (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    {D : RealComplexForm (TorusSpace E)} {χ : TorusSpace E → ℂ}

theorem Face.transforms_appell (u : C.Face) (aut : F.Multiplier (realLattice E Unit) D χ) :
    (u.frame F).Transforms (triplePeriods (realLattice E Unit))
      (fun l z => automorphy D χ (u.m l) (u.m z)) :=
  F.transforms_face (a := automorphy D χ) _ u.m (fun z => congrArg Over.Hom.left (u.lift z))
    u.periods aut

set_option maxHeartbeats 1500000 in
theorem comm_frame (aut : F.Multiplier (realLattice E Unit) D χ)
    (hD : IsAppellHumbert (L := realLattice E Unit) D χ) :
    ∃ G : AnalyticFrame (fun z => (tripleMap C.e z).left) (commLine H.bundle N),
      G.Transforms (triplePeriods (realLattice E Unit)) (fun _ _ => 1) ∧
      ∀ (w : Fin 3 → TorusSpace E) (i j k : H.I), G.value w (commIndex i j k) =
        (F.value (w 0 + N • w 1) i * F.value (N • w 0) k * F.value (w 1) j) *
        (F.value (N • w 0 + w 1) j * F.value (w 0) i * F.value (N • w 1) k)⁻¹ := by
  let x := Face.x C
  let y := Face.y C
  let ax := x.times N
  let by' := y.times N
  have m (w : C.Face) := w.transforms_appell F aut
  have u := ((m (x.plus by')).mul (m ax)).mul (m y)
  have v := ((m (ax.plus y)).mul (m x)).mul (m by')
  refine ⟨_,u.quotient v ?_ ?_,fun _ _ _ _ => rfl⟩
  · intro l hl w
    exact factor_nsmul N _ _ hD (hl 0) (hl 1)
  · intro l hl w
    exact mul_ne_zero (mul_ne_zero (WeilComparison.factor_ne _ hD ((ax.plus y).periods l hl))
      (WeilComparison.factor_ne _ hD (hl 0))) (WeilComparison.factor_ne _ hD (by'.periods _ hl))

end IntegralSection.Chart
end Colmez.Vacuum
