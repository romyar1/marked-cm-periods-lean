import ColmezArithmetic.SeparationWeilSimple

/-!
# Principal polarization and primitive section imply integral freeness

The chart used in the proof is made with the constant line. Thus
neither the dimension nor the class of the direct image of the theta
line enters the construction of its signed analytic frame.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Poincare
open IntegralSection Refinement WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
    {J : Type} (M : LineBundle B.A.left J)

local notation "D" => diagonalLine (associated M) (characteristic E)

variable {U e i hs M} {k : J} (Q : FiniteMarking U e i hs M k)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a)

include Q ha in
set_option maxHeartbeats 2300000 in
theorem FiniteMarking.basis {v : (D).H0 (𝓞 L)} (hv : SectionLine.Primitive v) :
    ∃ b : Module.Basis Unit (𝓞 L) ((D).H0 (𝓞 L)), b () = v := by
  let T := SectionLine.trivial U
  let C := bareChart U e i hs T (Q.periods ha)
  have hc : C.Covers := bare_covers U e i hs T (Q.periods ha)
  have act : C.Equivariant := bare_equivariant U e i hs T (Q.periods ha) ha
  have pol := associated_polarization C M hc Q.polarized
  have par := pol.parallelogram (characteristic E)
  obtain ⟨F,hF⟩ := C.metric_of_pairing_along hc act par Q.pairing
  have aut := C.signed_of_metric_along F (characteristic E) hc act hF
    (characteristic_trace E) rfl (pol.graph (characteristic E) (characteristic_trace E))
  exact C.basis_along F hc.1 aut hv

end Colmez.Vacuum.Poincare
