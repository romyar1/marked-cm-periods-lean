import ColmezArithmetic.SeparationVacuumGeneric
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness

/-!
# Nonvanishing descends by flat base change

A section nonzero on the complex fibre is a finite combination
of pullbacks from the algebraic model. At least one of those
pullbacks must be nonzero at the given point. We use the base
change theorem from Axiom Math, revision c578e9b1, in
`Lib/Shimura/AbelianScheme/CubeDedekindUniqueness.lean`.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
namespace PowerBase
variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E]
  {X : PullbackModel E N D.Sections D.J}

set_option maxHeartbeats 850000 in
theorem FibreMap.nonzero_reading (i : D.FibreMap X) (z : TorusSpace E) :
    ∃ p : D.Sections, X.read p z ≠ 0 := by
  let t := atGeneric X.u.expMap z
  obtain ⟨j,q,hj,hq⟩ := i.nonzero_pull t
  let β : D.k →+* X.O := (Spec.preimage i.base).hom
  have hflat : β.Flat := by
    let _ := β.toAlgebra
    exact inferInstanceAs (Module.Flat D.k X.O)
  have : CompactSpace D.A.left := QuasiCompact.compactSpace_of_compactSpace D.A.hom
  have : QuasiSeparatedSpace D.A.left :=
    (quasiSeparated_iff_quasiSeparatedSpace D.A.hom).mp inferInstance
  have hpb : IsPullback i.projection X.A.hom D.A.hom (specMap β) := by
    rw [show specMap β = i.base from Spec.map_preimage _]
    exact i.change.isPullback
  obtain ⟨n,c,u,he⟩ := CubePerf.DedekindUniq.exists_sum_sections_of_flat β hflat
    D.A X.A i.projection hpb D.L q
  obtain ⟨p,hp⟩ : ∃ p : D.Sections, p.val j (of ℂ) (t ≫ i.projection) ≠ 0 := by
    by_contra! h
    apply hq
    rw [he j (of ℂ) t hj]
    exact Finset.sum_eq_zero fun k _ => by rw [h (u k),mul_zero]
  exact ⟨p,i.reading_of_nonzero z hj p hp⟩

end PowerBase
end Colmez.Vacuum
