import ColmezArithmetic.SeparationWeilPoincare
import ColmezArithmetic.SeparationWeilMarkedFrame

/-!
# Marking the diagonal Poincaré pullback on the actual CM model

The Poincaré bundle is specified on the integral square. Its symmetry,
additivity and CM adjoint give the required polarized line, including
the correct algebraic characteristic, before passing to the fibre.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Poincare
open IntegralSection Refinement
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
    {J : Type} (P : LineBundle (B.A ⊗ B.A).left J)
    (basis : Module.Basis Unit (𝓞 L) ((diagonalLine P (characteristic E)).H0 (𝓞 L)))

local notation "H" => ofBasis (diagonalLine P (characteristic E)) basis

structure Marking (k : J) where
  polarization : Polarization P (𝓞 E)
  periods : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit
  inside : LandsIn (0 : Over.mk (complexBase σ) ⟶ B.A).left ((H).bundle.opens k)
  pairing : (bareChart U e i hs H periods).MarkedPairing

variable {U e i hs P basis} {k : J}
set_option maxHeartbeats 1200000 in
theorem Marking.origin (M : Marking U e i hs P basis k) : MarkedLine U e i hs H k :=
  ⟨M.periods,M.inside,M.polarization.graph _ (characteristic_trace E),M.pairing⟩

set_option maxHeartbeats 1500000 in
theorem Marking.polarized (M : Marking U e i hs P basis k) :
    (H).Polarized (B := B) σ E := by
  have h := M.polarization
  let g := isGroupBaseChange_counit (O := 𝓞 E) (A := B.A) (specMap (complexMap σ))
  refine ⟨Change.symmetric g (h.parallelogram _),?_⟩
  intro a T x y
  refine Change.adjoint g a (star a) ?_ x y
  intro Y v w
  change (diagonalLine P (characteristic E)).picClass.pairing (a • v) w =
    (diagonalLine P (characteristic E)).picClass.pairing v (star a • w)
  rw [h.pairing _ _ _ (characteristic_trace E),h.pairing _ _ _ (characteristic_trace E),
    h.adjoint]

end Colmez.Vacuum.Poincare
