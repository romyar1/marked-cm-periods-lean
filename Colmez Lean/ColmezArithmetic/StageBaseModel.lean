import ColmezArithmetic.StageBaseFrame
import ColmezArithmetic.StageBaseIsogeny
import ColmezArithmetic.PeriodLattice
import ColmezArithmetic.StageTangent

/-!
# Extension of a CM model and of its chosen Fock coordinates

The CM type and its enumeration do not change when extending the
coefficient field. The tangent coordinates are evaluated at the
restriction of each embedding, including their original phases.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMModel
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field T] [NumberField T] {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E}
    (B : CMModel η Φ) (κ : B.L →ₐ[ℚ] T)

set_option maxHeartbeats 950000 in
def extend : CMModel η Φ :=
  letI : Algebra B.L T := κ.toAlgebra
  { L := T
    φ := κ.comp B.φ
    n := B.n
    size := B.size
    τ := B.τ
    distinct := B.distinct
    covers := B.covers
    C := B.C.extend T
    D := B.D.extend T
    frame := B.C.extend_frame T B.frame κ rfl
    frame' := B.D.extend_frame T B.frame' κ rfl
    pair := B.C.extend_paired T B.pair
    isogeny := B.isogeny.extend T κ rfl }

theorem extend_eigen (h : B.Eigenchart) : (B.extend κ).Eigenchart := by
  intro a i j hij
  change κ (B.isogeny.m a i j) = 0
  exact (congrArg κ (h a i j hij)).trans (map_zero κ)

def extendFock (g : B.Fock) : (B.extend κ).Fock where
  z := fun σ => g.z (σ.comp κ.toRingHom)
  unit := fun i => Units.map (integralLabel κ).toMonoidHom (g.unit i)
  pairing := fun σ i => g.pairing (σ.comp κ.toRingHom) i

end Colmez.CMModel
