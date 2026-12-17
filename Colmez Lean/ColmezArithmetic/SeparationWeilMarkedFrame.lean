import ColmezArithmetic.SeparationWeilOrigin
import ColmezArithmetic.SeparationWeilConstruct

/-!
# The signed frame from the algebraic polarization and the marking

Test the trace-one characteristic in the Picard group and the
polarization on division points. Both are algebraic conditions on
the given line after specifying the exponential and its periods.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
open Refinement
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

structure MarkedLine (H : IntegralSection B.A) (k : H.I) where
  periods : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit
  inside : LandsIn (0 : Over.mk (complexBase σ) ⟶ B.A).left (H.bundle.opens k)
  characteristic : (ratio H.bundle (Refinement.characteristic E)).picClass = 0
  pairing : (bareChart U e i hs H periods).MarkedPairing

variable {U e i hs} {k : H.I}
set_option maxHeartbeats 1650000 in
def MarkedLine.signed (P : MarkedLine U e i hs H k)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a)
    (hpar : H.bundle.picClass.ParallelogramLaw) :
    H.SignedFrame B U e i hs k := by
  let C := bareChart U e i hs H P.periods
  have h := C.metric_of_pairing (bare_covers U e i hs H P.periods)
    (bare_equivariant U e i hs H P.periods ha) hpar P.pairing
  exact signedFrameOfMetric U e i hs H k P.periods ha P.characteristic P.inside h.choose h.choose_spec

end Colmez.Vacuum.IntegralSection
