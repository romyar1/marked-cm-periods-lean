import ColmezArithmetic.SeparationWeilDenominator

/-!
# Invertibility of the direct image of a marked principal polarization

An auxiliary projective embedding is only used to algebraize the
vacuum on the complex fibre. The integral module, its denominator and
the multiplication comparisons concern the trace-one line itself.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
open IntegralSection Refinement

section
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    {I : Type} {M : LineBundle B.A.left I} (C : H.Chart σ E)
    {J : Type} [Finite J] {T : LineBundle (fibre σ B.A).left J}
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (hc : C.Covers) (aut : F.Multiplier (realLattice E Unit) (fockForm _) (Chart.signedFactor E))
    (par : M.picClass.ParallelogramLaw)
    {r : I → PointFn (Spec (of (𝓞 L)))}
    (hr : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left).IsFrame r)
    (emb : T.IsProjEmbedding (fibre σ B.A).hom) (aux : T.picClass.ParallelogramLaw)

include C F hc aut par hr emb aux in
set_option maxHeartbeats 2200000 in
theorem IntegralSection.Chart.invertible_along : Module.Invertible (𝓞 L) (M.H0 (𝓞 L)) := by
  obtain ⟨s,hs⟩ := C.integral_section F hc aut par emb aux
  obtain ⟨D,hD⟩ := C.cubical F hc.1 aut par hr
  have hsurj : Function.Surjective D.expMap := by rw [hD]; exact C.onto
  obtain ⟨v,hv,hi,h⟩ := SectionLine.integral_ratios D hsurj (s := s) hs
  exact SectionLine.invertible hs (fun t => C.proportional_along F hc aut s t hs) hv hi h
end

namespace Poincare
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {U : CMExponential B.A d σ Λ} {I : Type}
    {e : InfinitePlace E ≃ I} {i : I ≃ Fin n} {s : I → ℂ} {hs : ∀ j, s j ≠ 0}
    {J : Type} {M : LineBundle B.A.left J}
    {k : J} (Q : FiniteMarking U e i hs M k)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a)
    {J' : Type} [Finite J'] {T : LineBundle (fibre σ B.A).left J'}
    (emb : T.IsProjEmbedding (fibre σ B.A).hom) (aux : T.picClass.ParallelogramLaw)

local notation "D" => diagonalLine (associated M) (characteristic E)

include Q ha emb aux in
set_option maxHeartbeats 2600000 in
theorem FiniteMarking.invertible : Module.Invertible (𝓞 L) ((D).H0 (𝓞 L)) := by
  let G := SectionLine.trivial U
  let C := bareChart U e i hs G (Q.periods ha)
  have hc : C.Covers := bare_covers U e i hs G (Q.periods ha)
  have act : C.Equivariant := bare_equivariant U e i hs G (Q.periods ha) ha
  have pol := associated_polarization C M hc Q.polarized
  have par := pol.parallelogram (characteristic E)
  obtain ⟨F,hF⟩ := C.metric_of_pairing_along hc act par Q.pairing
  have aut := C.signed_of_metric_along F (characteristic E) hc act hF
    (characteristic_trace E) rfl (pol.graph (characteristic E) (characteristic_trace E))
  let o : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A := 0
  have hz : ((D).pull o.left).picClass = 0 := by
    rw [← Pic.pull_picClass]
    change (D).picClass.atPoint (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A) = 0
    rw [diagonal_at,pol.zero]
  obtain ⟨r,hr⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero hz
  exact C.invertible_along F hc aut par hr emb aux

end Poincare
end Colmez.Vacuum
