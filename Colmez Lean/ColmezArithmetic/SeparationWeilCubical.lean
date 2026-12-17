import ColmezArithmetic.SeparationWeilFree
import New.Derivatives.Vacuum.CubicalFibreEvaluation

/-!
# Cubical normalization of the analytic chart

Normalize against the algebraic rigidification, simultaneously in
every open chart at the origin. The resulting chart reads the same
integral multiplication comparisons at every torsion order.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open New.ThetaTori New.WeilData ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {H : IntegralSection A}
    {σ : L →+* ℂ} {J : Type} {M : LineBundle A.left J} (C : H.Chart σ E)
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (hol : ∀ z, HolomorphicAt (fun w => (C.e w).left) z)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (par : M.picClass.ParallelogramLaw)
    {r : J → PointFn (Spec (of (𝓞 L)))}
    (hr : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left).IsFrame r)

private theorem signedFactor_realImage (l : Unit → E) :
    signedFactor E (realImage l) = (stdLattice.semichar (finiteImage l))⁻¹ := by
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  exact canonicalMultiplier_realImage hb l

include F hol aut in
set_option maxHeartbeats 1700000 in
theorem cubical : ∃ D : SignedCharts σ (ofParallelogram A M r hr par) E, D.expMap = C.e := by
  let o := (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left
  let b := New.Arakelov.complexBase σ
  let f : Over.mk b ⟶ Over.mk (𝟙 (Spec (of (𝓞 L)))) := Over.homMk b (Category.comp_id _)
  have ez : b ≫ o = (C.e 0).left := by
    change (f ≫ (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A)).left = _
    rw [comp_zero,map_zero]
  have hin (i : J) : LandsIn b ((M.pull o).opens i) ↔ LandsIn (C.e 0).left (M.opens i) := by
    change LandsIn b (o ⁻¹ᵁ M.opens i) ↔ _
    rw [landsIn_preimage,ez]
  obtain ⟨k,hk⟩ := M.exists_landsIn (C.e 0).left
  let d := F.value 0 k * r k (of ℂ) b
  have hd : d ≠ 0 := mul_ne_zero (F.nonzero 0 k hk) (hr.2 k _ _ ((hin k).mpr hk)).ne_zero
  refine ⟨⟨C.e,hol,fun l hl => (C.kernel _).mpr (mem_realLattice.mpr ⟨l,hl,rfl⟩),
      fun z i => F.value z i / d,fun z i hi => div_ne_zero (F.nonzero _ _ hi) hd,
      fun z i hi => (F.analytic _ _ hi).div analyticAt_const hd,?_,?_,?_⟩,rfl⟩
  · intro z i j hi hj
    change F.value z i / d * M.transition i j (of ℂ) (C.e z).left = F.value z j / d
    rw [div_mul_eq_mul_div,F.transition _ _ _ hi hj]
  · intro l hl z i hi
    have he := signedFactor_realImage (E := E) l
    change F.value (z + realImage l) i / d = ahMultiplier l z * (F.value z i / d)
    rw [aut _ (mem_realLattice.mpr ⟨l,hl,rfl⟩) _ _ hi,he,ahMultiplier,mul_div_assoc]
  · intro i hi
    change F.value 0 i / d * r i (of ℂ) b = 1
    rw [div_mul_eq_mul_div,div_eq_iff hd,one_mul]
    have he := hr.1.2 k i (of ℂ) b ((hin k).mpr hk) hi
    change r k (of ℂ) b = M.transition k i (of ℂ) (b ≫ o) * r i (of ℂ) b at he
    rw [ez] at he
    unfold d
    rw [he,← mul_assoc,F.transition _ _ _ hk ((hin i).mp hi)]

end Colmez.Vacuum.IntegralSection.Chart
