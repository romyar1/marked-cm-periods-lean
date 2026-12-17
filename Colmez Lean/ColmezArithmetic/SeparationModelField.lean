import ColmezArithmetic.SeparationModelPairing
import Lib.Shimura.AbelianScheme.CubeAbelianGeometry

/-!
# The algebraic model at the next division field

Change the field of definition and pull the line of level one back
along multiplication by N. This is the [2N] line with its own
algebraic inversion permutation.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral

namespace PowerBase
variable (D : PowerBase 1) {k : Type} [Field k] (f : D.k →+* k) (N : ℕ)

abbrev extendedA := (Over.pullback (specMap f)).obj D.A

abbrev projection : (Over.map (specMap f)).obj (D.extendedA f) ⟶ D.A :=
  (Over.mapPullbackAdj (specMap f)).counit D.A

abbrev multiple := (N • 𝟙 (D.extendedA f)).left ≫ (D.projection f).left

abbrev powerLine : LineBundle (D.extendedA f).left D.I := D.L.pull (D.multiple f N)

lemma power_line_class {c : Pic D.A.left} (hc : c.ParallelogramLaw)
    (h : D.L.picClass = c.pull ((2 : ℕ) • 𝟙 D.A).left) :
    (D.powerLine f N).picClass =
      (c.pull (D.projection f).left).pull ((2*N) • 𝟙 (D.extendedA f)).left := by
  have hs := Change.symmetric (isGroupBaseChange_counit (O := ℤ) (A := D.A) (specMap f)) hc
  rw [powerLine,← Pic.pull_picClass,multiple,Pic.pull_comp,h,pull_nsmul_eq_sq_smul hc,
    map_nsmul,map_nsmul,pull_nsmul_eq_sq_smul hs,pull_nsmul_eq_sq_smul hs,
    smul_smul,mul_pow]

lemma power_pulled :
    ∃ (I₀ : Type) (L₀ : LineBundle (D.extendedA f).left I₀), L₀.picClass.ParallelogramLaw ∧
      (D.powerLine f N).picClass = (L₀.pull ((2 * N) • 𝟙 (D.extendedA f)).left).picClass := by
  obtain ⟨I,L,hc,he⟩ := D.pulled
  rw [Nat.mul_one,← Pic.pull_picClass] at he
  exact ⟨I,L.pull (D.projection f).left,
    Change.symmetric (isGroupBaseChange_counit (O := ℤ) (A := D.A) (specMap f)) hc,
    D.power_line_class f N hc he⟩

theorem power_inversion :
    ∃ J : Equiv.Perm ((D.powerLine f N).H0 k),
      IsSectionLift (D.powerLine f N) (D.powerLine f N) (-𝟙 (D.extendedA f)).left J := by
  let _ := IsAbelianScheme.isIntegral_over_field (D.extendedA f)
  apply permutation_of_symmetric
  obtain ⟨I,L,hc,he⟩ := D.power_pulled f N
  rw [he,← Pic.pull_picClass,pull_nsmul_eq_sq_smul hc,map_nsmul,inversion_symmetric hc]

variable [NumberField k]

def expand : PowerBase N where
  k := k
  A := D.extendedA f
  integral := IsAbelianScheme.isIntegral_over_field _
  I := D.I
  L := D.powerLine f N
  pulled := D.power_pulled f N
  J := (D.power_inversion f N).choose

lemma expand_inversion : IsSectionLift (D.expand f N).L (D.expand f N).L
    (-𝟙 (D.expand f N).A).left (D.expand f N).J :=
  (D.power_inversion f N).choose_spec

end PowerBase
end Colmez.Vacuum
