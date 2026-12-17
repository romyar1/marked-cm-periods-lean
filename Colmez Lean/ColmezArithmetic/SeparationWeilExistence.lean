import ColmezArithmetic.SeparationWeilHolomorphic
import New.Derivatives.Vacuum.AlgebraicParallelogramSections
import New.Derivatives.Vacuum.ThetaPushforward

/-!
# Algebraic sections from the marked analytic vacuum

An auxiliary symmetric projective embedding of the complex fibre
allows the analytic section to be algebraized on the prescribed line.
Flat descent gives a nonzero section over the original ring of integers.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    {I : Type} {M : LineBundle B.A.left I} (C : H.Chart σ E)
    {J : Type} [Finite J] {T : LineBundle (fibre σ B.A).left J}
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (hc : C.Covers) (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (par : M.picClass.ParallelogramLaw)
    (emb : T.IsProjEmbedding (fibre σ B.A).hom) (aux : T.picClass.ParallelogramLaw)

abbrev fibreProjection (σ : L →+* ℂ) (B : HodgeChart L n) :
    (fibre σ B.A).left ⟶ B.A.left := (projection σ B.A).left

include F hc aut par emb aux in
set_option maxHeartbeats 2200000 in
theorem geometric_section :
    ∃ v : (M.pull (fibreProjection σ B)).H0 ℂ, v ≠ 0 := by
  obtain ⟨U,hΛ,hU⟩ := C.fibre_uniform hc
  let p := fibreProjection σ B
  let t := atGeneric (O := ℂ) U.expMap
  have hi (z : TorusSpace E) (i : I) : LandsIn (t z) ((M.pull p).opens i) ↔
      LandsIn (C.e z).left (M.opens i) := by
    change LandsIn _ (p ⁻¹ᵁ M.opens i) ↔ _
    rw [landsIn_preimage,show t z ≫ p = _ from hU z]
  have hp : Pic.ParallelogramLaw (A := fibre σ B.A) (M.pull p).picClass := by
    rw [← Pic.pull_picClass]
    exact Change.symmetric (isGroupBaseChange_counit (O := ℤ) (A := B.A) (complexBase σ)) par
  obtain ⟨v,hv⟩ := ERH.VacuumDescent.CubicalFibreModel.exists_section_of_analytic_parallelogram
    U emb aux hp (C.vacuumValue F) (fun z i h => C.vacuumValue_analytic F z i ((hi z i).mp h))
    (fun z i j h h' => by
      change _ = M.transition i j (of ℂ) (t z ≫ p) * _
      rw [show t z ≫ p = _ from hU z]
      exact C.vacuumValue_transition F z i j ((hi z i).mp h) ((hi z j).mp h'))
    (fun l hl z i h => C.vacuumValue_period F aut l (hΛ ▸ hl) z i ((hi z i).mp h))
  obtain ⟨z,i,hz,hne⟩ := C.vacuumValue_ne F
  refine ⟨v,fun he => hne ?_⟩
  rw [← hv z i ((hi z i).mpr hz),he]
  rfl

include F hc aut par emb aux in
set_option maxHeartbeats 1800000 in
theorem integral_section : ∃ v : M.H0 (𝓞 L), v ≠ 0 := by
  obtain ⟨v,hv⟩ := C.geometric_section F hc aut par emb aux
  let _ := σ.toAlgebra
  let _ := (complexMap σ).toAlgebra
  let _ : IsScalarTower (𝓞 L) L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CompactSpace B.A.left := QuasiCompact.compactSpace_of_compactSpace B.A.hom
  exact ERH.VacuumDescent.ThetaPushforward.exists_nonzero_of_geometric_section
    (F := L) (C := ℂ) B.A M v hv

end Colmez.Vacuum.IntegralSection.Chart
