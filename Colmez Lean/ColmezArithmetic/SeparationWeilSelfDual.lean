import ColmezArithmetic.SeparationWeilAxisExponential
import New.Derivatives.Vacuum.HodgeSelfDualRealLattice

/-!
# Self-duality after labeling the CM places

Permuting the coordinates preserves the Hodge pairing. For the marked
Weil lattice both CM exponentials can therefore be taken to be the
specified exponential of the same scheme at the initial embedding.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry NumberField CommRingCat
open scoped Classical ComplexConjugate
namespace Colmez.CMExponential
open Vacuum ERH.Colmez
variable {E : Type} [Field E] [CMType E] {n : ℕ} (j : InfinitePlace E ≃ Fin n)

theorem placeCoordinates_pairing (w z : TorusSpace E) :
    hodgePeriodPairing _ (placeCoordinates j w) (placeCoordinates j z) =
      hodgePeriodPairing _ w z := by
  change (∑ k, (placeCoordinates j w k * conj (placeCoordinates j z k)).im) / Real.pi =
    (∑ k, (w k * conj (z k)).im) / Real.pi
  let a : Fin n ≃ InfinitePlace E × Unit := j.symm.trans (Equiv.prodPUnit _).symm
  congr 1
  simp only [placeCoordinates_apply]
  exact Equiv.sum_comp a (fun k => (w k * conj (z k)).im)

variable [WeilData E] {Q : Over (Spec (of ℂ))} [AddObj Q]
    (u : Uniformisation Q (TorusSpace E))

theorem placeCoordinates_dual (lat : u.lattice = realLattice E Unit) :
    (hodgePeriodPairing _).dualSubmodule (transportedLattice u (placeCoordinates j)) =
      transportedLattice u (placeCoordinates j) := by
  let F := placeCoordinates j
  have mem (v : TorusSpace E) :
      F v ∈ transportedLattice u F ↔ v ∈ u.lattice := by
    change F.symm (F v) ∈ u.lattice ↔ _
    rw [F.symm_apply_apply]
  have dual : (hodgePeriodPairing _).dualSubmodule u.lattice = u.lattice := by
    rw [lat,dualSubmodule_hodgePeriodPairing_realLattice]
  ext y
  obtain ⟨w,rfl⟩ := F.surjective y
  rw [mem,← show w ∈ (hodgePeriodPairing _).dualSubmodule u.lattice ↔ w ∈ u.lattice by rw [dual]]
  rw [LinearMap.BilinForm.mem_dualSubmodule,LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h z hz
    rw [← placeCoordinates_pairing j w z]
    exact h (F z) ((mem z).mpr hz)
  · intro h y hy
    obtain ⟨z,rfl⟩ := F.surjective y
    rw [show hodgePeriodPairing _ (F w) (F z) = _ from placeCoordinates_pairing j w z]
    exact h z ((mem z).mp hy)

end Colmez.CMExponential
