import Lib.CM.Colmez.HodgeDualTheorem23
import Lib.CM.Colmez.HodgeDualPair
import Lib.CM.Colmez.FaltingsHeightFunction
import Lib.CM.Colmez.CyclicLatticeIndex
import Lib.Shimura.AbelianScheme.Basic

/-!
# Hodge dual periods on two abelian schemes

We work over the ring of integers of the field of definition. The height
on the left is the chart-independent function of a scheme. At every
complex embedding the two uniformizations use Hodge dual lattices.
-/
noncomputable section
open New New.Arakelov New.Colmez CategoryTheory AlgebraicGeometry CommRingCat NumberField Module
open scoped Classical Real
namespace Colmez

structure HodgeChart (L : Type) [Field L] [NumberField L] (n : ℕ) where
  A : Over (Spec (of (𝓞 L)))
  [abelian : IsAbelianScheme A]
  sm : SmoothOfRelativeDimension n A.hom
  V : A.left.Opens
  z : Fin n → Γ(A.left, V)
  m : ℤ → Matrix (Fin n) (Fin n) (of L)
  chart : IsLieChart A (genericBase L) V z m
  t : (L →+* ℂ) → Fin n → ℂ
  regular : ∀ σ i, t σ i ≠ 0
  κ : (L →+* ℂ) → ℝ
  pos : ∀ σ, 0 < κ σ

attribute [instance] HodgeChart.abelian

namespace HodgeChart
variable {L : Type} [Field L] [NumberField L] {n : ℕ} (C D : HodgeChart L n)

abbrev lattice := lieLattice C.A C.z

def index : ℕ := (coordLattice (𝓞 L) L (Fin n)).toAddSubgroup.relIndex C.lattice.toAddSubgroup

def height : ℝ := faltingsHeight C.A

def part (i : Fin n) : ℝ := hodgeMarkedHeight L C.t D.t i

theorem fg : C.lattice.FG := lieLattice_fg C.sm C.chart

theorem det (σ : L →+* ℂ) : (Matrix.diagonal (C.t σ)).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => C.regular σ i

def Paired : Prop :=
  ∀ σ : L →+* ℂ, ∃ (e : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ C.A))
    (e' : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ D.A))
    (Λ : Submodule ℤ (Fin n → ℂ)) (_ : DiscreteTopology Λ), IsZLattice ℝ Λ ∧
    IsPeriodDatumOn C.A C.z σ e Λ (Matrix.diagonal (C.t σ)) (C.κ σ) ∧
    IsPeriodDatumOn D.A D.z σ e' ((ERH.Colmez.hodgePeriodPairing (Fin n)).dualSubmodule Λ)
      (Matrix.diagonal (D.t σ)) (D.κ σ)

theorem height_eq (hd : ∀ σ, IsPeriodDatum C.A C.z σ (Matrix.diagonal (C.t σ)) (C.κ σ)) :
    C.height = faltingsHeightInChart C.A C.z (fun σ => Matrix.diagonal (C.t σ)) C.det C.κ C.pos :=
  faltingsHeight_eq C.sm C.chart ⟨_, C.det, C.κ, C.pos, hd, rfl⟩

theorem height_sub_sum [NeZero n] (h : C.Paired D)
    (he : D.height = C.height)
    (hc : ∀ i, (Pi.single i 1 : Fin n → L) ∈ C.lattice)
    (hd : ∀ i, (Pi.single i 1 : Fin n → L) ∈ D.lattice) :
    C.height - ∑ i, C.part D i =
      -(Real.log C.index + Real.log D.index) / (2 * finrank ℚ L) := by
  have ht := C.height_eq fun σ => by
    obtain ⟨e, _, Λ, _, _, ha, _⟩ := h σ
    exact (isPeriodDatum_iff_exists_on _ _).mpr ⟨e, Λ, ha⟩
  have ht' := D.height_eq fun σ => by
    obtain ⟨_, e', _, _, _, _, hb⟩ := h σ
    exact (isPeriodDatum_iff_exists_on _ _).mpr ⟨e', _, hb⟩
  have hk (σ : L →+* ℂ) : C.κ σ * D.κ σ = 1 := by
    obtain ⟨e, e', Λ, hdisc, hz, ha, hb⟩ := h σ
    exact kappa_mul_kappa_eq_one (C.pos σ) (D.pos σ) ha hb
  rw [ht]
  exact sub_sum_hodgeMarkedHeight_eq C.A C.z D.A D.z C.t D.t C.regular D.regular C.det D.det
    C.κ D.κ C.pos D.pos hk C.fg hc D.fg hd (ht'.symm.trans (he.trans ht))

end HodgeChart
end Colmez
