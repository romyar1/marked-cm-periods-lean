import ColmezArithmetic.SeparationWeilIdentity
import ColmezArithmetic.StageBaseExponential
import ColmezArithmetic.TypeEnumeration

/-!
# Two dual period systems on one primitive CM chart

The arithmetic group, order action, primitive integral coordinates and
cyclic lattice are shared. The identity isogeny has degree and all
tangent entries equal to one. The specified first exponential is
recovered from the period data even after the existential choice in
the definition of the CM model.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {Λ : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (P : PrimitiveEigen A e) (sm : SmoothOfRelativeDimension n A.hom)
    (hi : Function.Injective e) (U : ∀ σ, CMExponential A e σ (Λ σ))
    (V : ∀ σ, CMExponential A e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))

set_option maxHeartbeats 1600000 in
def PrimitiveEigen.identityIsogeny :
    HodgeChart.Isogeny (P.hodge sm hi U) (P.hodge sm hi V) e where
  action := inferInstanceAs (ModuleObj (𝓞 E) A)
  action' := inferInstanceAs (ModuleObj (𝓞 E) A)
  m := fun a => Matrix.diagonal fun i => e i a
  m' := fun a => Matrix.diagonal fun i => e i a
  hC := P.chart
  hD := P.chart
  label := fun _ _ => Matrix.diagonal_apply_eq _ _
  label' := fun _ _ => Matrix.diagonal_apply_eq _ _
  f := 𝟙 A
  additive := inferInstanceAs (IsAdditive (𝟙 A))
  c := fun _ => 1
  nonzero := fun _ => one_ne_zero
  tangent := by
    change LinearMap.toMatrix' (tangentMapₗ (𝟙 A) P.z P.chart P.chart (genDualBase_eq L)) =
      Matrix.diagonal (fun _ : Fin n => (1 : L))
    have ho : 𝟙 A = (1 : 𝓞 E) • 𝟙 A := (one_smul _ _).symm
    rw [toMatrix'_tangentMapₗ_congr ho P.chart P.chart,
      toMatrix'_tangentMapₗ_smul_id _ P.chart]
    exact congrArg Matrix.diagonal (funext fun i => (e i).map_one)
  degree := 1
  degree_ne := one_ne_zero
  kernel := (IntegralIsogeny.identity (E := E) A).kernel
  factor := fun p hp =>
    ((IntegralIsogeny.identity (E := E) A).factor p hp).in_chart P.chart P.chart hi

namespace PairedModel
variable (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (ψ : K →ₐ[ℚ] L)
local notation "m" => typeDimension η Φ
local notation "d" => fun i => ψ.comp (typeLabel η Φ i)

structure Data (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A] where
  size : 2 * m = Module.finrank ℚ E
  smooth : SmoothOfRelativeDimension m A.hom
  chart : PrimitiveEigen A d
  frame : CyclicFrame d (lieLattice A chart.z)
  periods : (L →+* ℂ) → Submodule ℤ (Fin m → ℂ)
  first : ∀ σ, CMExponential A d σ (periods σ)
  second : ∀ σ, CMExponential A d σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (periods σ))

variable {η Φ ψ} (D : Data η Φ ψ A)

set_option maxHeartbeats 1600000 in
def Data.model : CMModel η Φ where
  L := L
  φ := ψ
  n := m
  size := D.size
  τ := typeLabel η Φ
  distinct := typeLabel_injective η Φ
  covers := typeLabel_range η Φ
  C := D.chart.hodge D.smooth (label_comp_injective (typeLabel_injective η Φ) ψ) D.first
  D := D.chart.hodge D.smooth (label_comp_injective (typeLabel_injective η Φ) ψ) D.second
  frame := D.frame
  frame' := D.frame
  pair := D.chart.paired D.chart D.smooth D.smooth
    (label_comp_injective (typeLabel_injective η Φ) ψ) D.first D.second
  isogeny := D.chart.identityIsogeny D.smooth
    (label_comp_injective (typeLabel_injective η Φ) ψ) D.first D.second

theorem Data.eigen : D.model.Eigenchart := by
  intro a i j h
  change Matrix.diagonal (fun k => ψ (typeLabel η Φ k a)) i j = 0
  exact Matrix.diagonal_apply_ne _ h

theorem Data.exponential (σ : L →+* ℂ) :
    letI := D.model.isogeny.action
    (D.model.exponential D.eigen σ).u = (D.first σ).u :=
  D.model.C.period_unique σ (D.model.exponential_datum D.eigen σ)
    ((D.chart.metrics (label_comp_injective (typeLabel_injective η Φ) ψ) D.first).datum σ)

end PairedModel
end Colmez
