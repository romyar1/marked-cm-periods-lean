import ColmezArithmetic.SeparationWeilFibre

/-!
# The holomorphic section in the canonical signed frame

The vacuum theta function divided by the frame has the transition
functions of the integral line. It is periodic, and it is nonzero at
some point of the marked fibre.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open New.ThetaTori New.WeilData Filter Topology
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {H : IntegralSection A}
    {σ : L →+* ℂ} {J : Type} {M : LineBundle A.left J} (C : H.Chart σ E)
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))

def vacuumValue (z : TorusSpace E) (j : J) : ℂ :=
  entireTheta (stdSpace E Unit).vacElem z / F.value z j

theorem vacuumValue_ne :
    ∃ z i, LandsIn (C.e z).left (M.opens i) ∧ C.vacuumValue F z i ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (stdSpace E Unit).entireTheta_vacElem_ne_zero
  obtain ⟨i,hi⟩ := M.exists_landsIn (C.e z).left
  exact ⟨z,i,hi,div_ne_zero hz (F.nonzero _ _ hi)⟩

theorem vacuumValue_analytic (z : TorusSpace E) (i : J)
    (hi : LandsIn (C.e z).left (M.opens i)) : AnalyticAt ℂ (C.vacuumValue F · i) z := by
  have ha : Differentiable ℂ (entireTheta (stdSpace E Unit).vacElem) :=
    (stdSpace E Unit).isThetaFunction_vacElem.1
  exact (analyticAt_of_eventually_differentiableAt (.of_forall ha)).div (F.analytic z i hi) (F.nonzero _ _ hi)

theorem vacuumValue_transition (z : TorusSpace E) (i j : J)
    (hi : LandsIn (C.e z).left (M.opens i)) (hj : LandsIn (C.e z).left (M.opens j)) :
    C.vacuumValue F z i = M.transition i j (of ℂ) (C.e z).left * C.vacuumValue F z j := by
  rw [vacuumValue,vacuumValue,← mul_div_assoc,div_eq_div_iff (F.nonzero _ _ hi) (F.nonzero _ _ hj),
    ← F.transition _ _ _ hi hj]
  ring

include aut in
theorem vacuumValue_period (l : TorusSpace E) (hl : l ∈ realLattice E Unit)
    (z : TorusSpace E) (i : J) (hi : LandsIn (C.e z).left (M.opens i)) :
    C.vacuumValue F (z+l) i = C.vacuumValue F z i := by
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  have ht := (mem_thetaSpace_iff_isThetaFunction hb).mpr (stdSpace E Unit).isThetaFunction_vacElem
  rw [vacuumValue,vacuumValue,ht.2 l hl z,aut _ hl _ _ hi]
  exact mul_div_mul_left _ _ (WeilComparison.factor_ne z Refinement.signed_appell hl)

end Colmez.Vacuum.IntegralSection.Chart
