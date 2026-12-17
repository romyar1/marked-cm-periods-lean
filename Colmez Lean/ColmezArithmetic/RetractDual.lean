import SharedLean.CM.PeriodSplitting
import SharedLean.CM.PeriodAdjoint
import Lib.CM.Colmez.HodgeDualPair

/-!
# Splitting the Hodge-dual lattice by the adjoint projection

The normalization by π in the integral period pairing is the same in
both dimensions. It survives passage to the summand and its dual.
-/
noncomputable section
open New ERH.Colmez
open scoped Classical ComplexConjugate
namespace SharedLean.CM.PeriodSummand
variable {m n : ℕ} {r : Fin n → Fin m} {Δ : Submodule ℤ (Fin m → ℂ)}
    {Λ : Submodule ℤ (Fin n → ℂ)}

theorem hodge_adjoint (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (y : Fin n → ℂ) (x : Fin m → ℂ) :
    hodgePeriodPairing _ (periodAdjoint f y) x = hodgePeriodPairing _ y (f x) := by
  change (∑ i, (periodAdjoint f y i * conj (x i)).im) / Real.pi =
    (∑ j, (y j * conj (f x j)).im) / Real.pi
  rw [← Complex.im_sum,← Complex.im_sum,periodAdjoint_pair]

theorem into_dual (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hf : ∀ x ∈ Δ, f x ∈ Λ)
    (y : Fin n → ℂ) (hy : y ∈ (hodgePeriodPairing _).dualSubmodule Λ) :
    periodAdjoint f y ∈ (hodgePeriodPairing _).dualSubmodule Δ := by
  rw [LinearMap.BilinForm.mem_dualSubmodule] at hy ⊢
  intro x hx
  rw [hodge_adjoint]
  exact hy (f x) (hf x hx)

def hodgeDual (P : PeriodSummand r Δ Λ) :
    PeriodSummand r ((hodgePeriodPairing _).dualSubmodule Δ)
      ((hodgePeriodPairing _).dualSubmodule Λ) where
  f := periodAdjoint P.g
  g := periodAdjoint P.f
  left := by rw [← periodAdjoint_comp,P.left,periodAdjoint_id]
  into := into_dual P.g P.back
  back := into_dual P.f P.into
  forward d := periodAdjoint_commute P.g (a := d ∘ r) (b := d) (P.reverse (star d))
  reverse d := periodAdjoint_commute P.f (a := d) (b := d ∘ r) (P.forward (star d))

def dual_on_host (P : PeriodSummand r Δ Λ) (h : (hodgePeriodPairing _).dualSubmodule Λ = Λ) :
    PeriodSummand r ((hodgePeriodPairing _).dualSubmodule Δ) Λ :=
  h ▸ P.hodgeDual

theorem full (P : PeriodSummand r Δ Λ) [IsFullRankLattice Λ] :
    IsFullRankLattice Δ :=
  letI : DiscreteTopology Δ := P.discrete
  letI : IsZLattice ℝ Δ := ⟨P.span_top⟩
  inferInstance

end SharedLean.CM.PeriodSummand
