import ColmezArithmetic.BostRigid

/-!
# The marked coordinates read the section of the rigidified model exactly
-/

noncomputable section
namespace Colmez.Vacuum.IntegralSection.Chart

open New New.Arakelov New.Space New.WeilData NumberField CategoryTheory AlgebraicGeometry CommRingCat
open New.ThetaTori ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical ComplexConjugate
variable {L E : Type} [Field L] [NumberField L] [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {H : IntegralSection A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {k : H.I}

set_option maxHeartbeats 1500000 in
theorem Local.principal_chart (P : C.Local k)
    (hol : ∀ z, HolomorphicAt (fun w => (C.e w).left) z)
    (aut : P.F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hk : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left (H.bundle.opens k))
    (par : H.bundle.picClass.ParallelogramLaw) :
    let Q := H.principal_model k hk par
    ∃ D : SignedCharts σ (Q.model par) E, D.expMap = C.e ∧
      D.sectionFunction Q.section = C.read (H.basis ()) := by
  intro Q
  let o := (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A).left
  let b := New.Arakelov.complexBase σ
  let f : Over.mk b ⟶ Over.mk (𝟙 (Spec (of (𝓞 L)))) := Over.homMk b (Category.comp_id _)
  have ez : b ≫ o = (C.e 0).left := by
    change (f ≫ (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ A)).left = _
    rw [comp_zero,map_zero]
  have hm (l : Unit → E) :
      signedFactor E (realImage l) = (stdLattice.semichar (finiteImage l))⁻¹ := by
    let a : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
    have ha (u : TorusSpace E) (x : InfinitePlace E × Unit) :
        a u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
    exact canonicalMultiplier_realImage ha l
  have hr (i : H.I) (hi : LandsIn b ((H.bundle.pull o).opens i)) :
      P.F.value 0 i * H.bundle.transition i k (of ℂ) (b ≫ o) = 1 := by
    have hi' : LandsIn (C.e 0).left (H.bundle.opens i) := ez ▸ landsIn_preimage.mp hi
    rw [ez,P.F.transition _ _ _ hi' P.inside,P.rigid]
  let D : SignedCharts σ (Q.model par) E :=
    ⟨C.e,hol,fun l hl => (C.kernel _).mpr (mem_realLattice.mpr ⟨l,hl,rfl⟩),
      P.F.value,P.F.nonzero,P.F.analytic,P.F.transition,
      fun l hl z i hi => by
        rw [aut _ (mem_realLattice.mpr ⟨l,hl,rfl⟩) _ _ hi,hm,ahMultiplier],
      hr⟩
  refine ⟨D,rfl,?_⟩
  funext z
  rw [D.sectionFunction_eq Q.isSection (i := C.index z) (C.inside z)]
  exact congrArg (fun t => t * (H.basis ()).val (C.index z) (of ℂ) (C.e z).left) (P.frame z)

end Colmez.Vacuum.IntegralSection.Chart
