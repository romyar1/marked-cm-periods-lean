import ColmezArithmetic.SeparationExpansionGauge
import ColmezArithmetic.SeparationVacuumFlat

/-!
# Algebraic scalar multiplication in the theta coordinates

Rigidification at zero identifies the actual reading of any
section there with the chosen embedding of a number-field element.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E]
    {X : PullbackModel E N D.Sections D.J} (b : D.FibreMap X)

set_option maxHeartbeats 800000 in
theorem read_smul (r : D.k) (q : D.Sections) : X.read (r • q) = b.embedding r • X.read q := by
  funext z
  obtain ⟨u,hu⟩ := b.sections
  obtain ⟨i,hi⟩ := (X.coords.hasFieldCoords z).exists_ne_zero
  obtain ⟨j,hj⟩ := D.L.exists_landsIn (b.point z)
  have hθ := ((X.coords.hasFieldCoords z) i).1.mpr (isUnit_iff_ne_zero.mpr hi)
  have ht (p : D.Sections) : X.read p z / X.θ z i =
      u (i,j) (of ℂ) (atGeneric X.u.expMap z) * p.val j (of ℂ) (b.point z) := by
    rw [← (thetaEval_eq_iff X.coords (X.sectionOf p) (X.read p)).mp rfl i z hi]
    exact hu.2 p i j _ _ hθ hj
  have hs : (r • q).val j (of ℂ) (b.point z) = b.embedding r * q.val j (of ℂ) (b.point z) := by
    change (Spec.preimage (b.point z ≫ D.A.hom)).hom r * _ = _
    rw [point_base,Spec.preimage_map]
    rfl
  change X.read (r • q) z = b.embedding r * X.read q z
  apply (div_left_inj₀ hi).mp
  rw [ht,hs,mul_div_assoc,ht,mul_left_comm]

variable {b} {j : D.I}

lemma LocalFrame.read_zero (V : b.LocalFrame j) (hv : V.factor 0 = 1) (q : D.Sections) :
    X.read q 0 = b.embedding (q.val j (of D.k) (0 : D.Points).left) := by
  rw [(V.factor_read q).eq_of_nhds,hv,mul_one]
  exact value_origin (q.property.1.1 j) V.inside

end PowerBase.FibreMap
end Colmez.Vacuum
