import ColmezArithmetic.BostSigned
import ColmezArithmetic.BostDivision

/-!
# Passing the division readings to the unscaled basis coefficient
-/

noncomputable section
namespace Colmez.Vacuum.IntegralSection.Chart

open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
open Refinement

variable {L E : Type} [Field L] [NumberField L] [Field E] [CMType E] [WeilData E]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {k : H.I}

set_option maxHeartbeats 1750000 in
theorem Local.primitive_basis (P : C.Local k) (hc : C.Covers)
    (aut : P.F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hk : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (H.bundle.opens k))
    (par : H.bundle.picClass.ParallelogramLaw)
    {c : ℂ} (he : C.read (H.basis ()) = sectionFn E c) :
    (∀ z, IsIntegral ℤ (vacuumAt E c z)) ∧ UnitReadings E c := by
  obtain ⟨D,hd,he'⟩ := P.principal_chart hc.1 aut hk par
  obtain ⟨U,_,hu⟩ := C.fibre_uniform hc
  refine division_readings (H.principal_model k hk par) par D U ?_ (he'.trans he)
  intro z
  rw [hd]
  exact hu z

end Colmez.Vacuum.IntegralSection.Chart
