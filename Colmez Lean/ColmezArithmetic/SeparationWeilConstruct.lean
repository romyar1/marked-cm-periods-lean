import ColmezArithmetic.SeparationWeilMetric
import ColmezArithmetic.SeparationSignStage

/-!
# A normalized signed frame on every conjugate model

Only the abstract torus chart of a conjugate model is needed to
construct its metric from the integral line. The trace-one graph then
fixes the semicharacter. No analytic trivialization is chosen in advance.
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
    (U : CMExponential B.A d σ Λ)
    {I : Type} (e : InfinitePlace E ≃ I) (i : I ≃ Fin n)
    {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

def bareChart (H : IntegralSection B.A)
    (hp : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit) : H.Chart σ E := by
  choose j hj using fun z => H.bundle.exists_landsIn (axisMap B U e i hs z).left
  exact ⟨axisMap B U e i hs,U.surj.comp (Axis.linear e i (B.regular σ) hs).surjective,
    fun z => (U.ker _).trans (hp z),j,hj,fun _ => 1⟩

theorem bare_covers (H : IntegralSection B.A)
    (hp : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit) :
    (bareChart U e i hs H hp).Covers :=
  Chart.covers_of_linear _ U (Axis.linear e i (B.regular σ) hs) (fun _ => rfl)

theorem bare_equivariant (H : IntegralSection B.A)
    (hp : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a) :
    (bareChart U e i hs H hp).Equivariant := by
  intro a z
  change U.u (Axis.linear e i (B.regular σ) hs (diagonal a z)) =
    a • U.u (Axis.linear e i (B.regular σ) hs z)
  rw [Axis.linear_action e i (B.regular σ) hs d σ ha,U.action]

variable (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (R : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    {d' : Fin n → Fibre E ρ →ₐ[ℚ] L} {Λ' : Submodule ℤ (Fin n → ℂ)}
    (U' : CMExponential B.A d' ((ρ : ℂ →+* ℂ).comp σ) Λ')
    (e' : InfinitePlace (Fibre E ρ) ≃ I)

set_option maxHeartbeats 1650000 in
def conjugateFrame (k : H.I) (hc : C.Covers) (act : C.Equivariant)
    (hp : ∀ z, Axis.linear e' i (B.regular ((ρ : ℂ →+* ℂ).comp σ)) hs z ∈ Λ' ↔
      z ∈ realLattice (Fibre E ρ) Unit)
    (ha : ∀ v : InfinitePlace (Fibre E ρ), ∀ a : 𝓞 (Fibre E ρ),
      ((ρ : ℂ →+* ℂ).comp σ) (d' (i (e' v)) a) = Φ v a)
    (hpar : H.bundle.picClass.ParallelogramLaw)
    (aut : R.Multiplier (realLattice E Unit) (fockForm _) (Chart.signedFactor E))
    (pair : Pairing (CMType.conjBy (E := E) ρ).toPlaceEmbedding ρ)
    (hd : C.MarkedDivision ρ (bareChart U' e' i hs H hp))
    (hg : (ratio H.bundle (characteristic (Fibre E ρ))).picClass = 0)
    (hi : LandsIn (0 : Over.mk (complexBase σ) ⟶ B.A).left (H.bundle.opens k)) :
    H.SignedFrame B U' e' i hs k := by
  have h := C.conjugate_metric ρ (bareChart U' e' i hs H hp) R hc
    (bare_covers U' e' i hs H hp) act (bare_equivariant U' e' i hs H hp ha) hd hpar aut pair
  exact signedFrameOfMetric U' e' i hs H k hp ha hg (conjugate_inside hi ρ) h.choose h.choose_spec

end Colmez.Vacuum.IntegralSection
