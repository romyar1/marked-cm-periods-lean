import ColmezArithmetic.GoodCommon
import ColmezArithmetic.GoodRamifiedMatrix
import ColmezArithmetic.GoodAddition

/-!
# One unscaled smooth matrix expansion at every nonterminal prime
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val])

/-- Input at ramified primes on the unscaled chart. Only the
one-axis formal exponential is assumed integral at its Cartier radius. -/
structure FixedChart : Prop where
  action : s.SmoothSimilitudes M B p ι e P U
  addition : SmoothAddition P
  axis : ∀ (i : I) (b : ℂ_[p.val]), ‖b‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i)) →
    ∀ j, Integral (rescale (Pi.single i b) (P.u j))

omit [IsGalois ℚ K] in
theorem fixedChart_integral (h : s.FixedChart M B p ι e P U)
    (t : I → ℂ_[p.val]) (ht : ∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) :
    ∀ j, Integral (rescale t (P.u j)) := by
  refine simultaneous h.addition t ?_ (fun i => h.axis i _ (ht i))
  intro i
  rw [ht]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.property.one_le)
    (neg_nonpos.mpr (s.radius_nonneg M B p ι _))

variable (L : Local.Family I p.val)

/-- The unscaled input common to ordinary, good and fixed-prime
estimates. There are no scaled frame comparisons or jet estimates. -/
def UnscaledData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q → s.FixedChart M B p ι e P U) ∧
    (¬p.val ∣ a.Q → p.val ≤ Y x → s.MarkedParameters M B p ι e P)

omit [IsGalois ℚ K] in
theorem fixedGeometry_of_unscaled (hp : p.val ∣ a.Q) (h : s.UnscaledData M B p ι e L) :
    s.FixedGeometry M B p ι e L := by
  obtain ⟨T,hT,P,U,hU,hG,hd,_⟩ := h
  exact s.fixedGeometry_of_smooth M B p ι e L hU (hd hp).action hG
    (s.fixedChart_integral M B p ι e P U (hd hp))

omit [IsGalois ℚ K] in
theorem goodGeometry_of_unscaled (hp : ¬p.val ∣ a.Q) (h : s.UnscaledData M B p ι e L) :
    s.OrdinaryData M B p ι e L ∧ (p.val ≤ Y x → s.CartierData M B p ι e L) := by
  obtain ⟨T,hT,P,U,hU,hG,_,hm⟩ := h
  exact s.estimates_of_original M B p ι e L hp ⟨T,hT,P,U,hU,hG,hm hp⟩
end Colmez.ChosenBottom.Stage
