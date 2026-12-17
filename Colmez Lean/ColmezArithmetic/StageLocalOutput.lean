import ColmezArithmetic.StageLocalFamily
import ColmezArithmetic.GoodReadingField

/-!
# Changing the field of values at a nonterminal place

One comparison with the algebraic closure of the local field suffices
for the output coordinate. Its extension to the completed field is
needed only for the individual analytic germs.
-/
noncomputable section
open New New.Space NumberField SharedLean SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (p : Nat.Primes)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (σ : B.L →+* ℂ)
    (D₀ : Budget a) (t : InfinitePlace s.L → ℂ) (c : ℂ)

def LocalProduct (z : ℂ) : Prop :=
  ∀ η : ℂ ≃+* PadicAlgCl p.val,
    letI : PadicPlace p.val := ⟨complexToCp η⟩
    z ∈ productSpan (embValRing (p := p.val)).toSubring (s.localValues hx l hc p.val t c) (m x)

set_option maxHeartbeats 850000 in
theorem local_output (ρ : B.L →+* PadicAlgCl p.val) (y : B.L)
    (hz : s.LocalProduct hx l hc p t c (σ y))
    (h : ∀ η, s.CommonJets hx l hc p η t c M B σ) :
    s.PoincareLocalExpansion M B p ρ l D₀ (ρ y) := by
  obtain ⟨η,hη⟩ := New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl σ ρ σ.injective ρ.injective
  have he : η.toRingHom.comp σ = ρ := RingHom.ext hη
  have h₀ := s.poincare_of_product hx l hc p η t c M B σ D₀ (hz η) (h η)
  rw [he,hη] at h₀
  exact h₀

end Colmez.ChosenBottom.Stage
