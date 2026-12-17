import ColmezArithmetic.GoodUnramifiedChart
import ColmezArithmetic.GoodWildInput

/-!
# Original matrix and smooth factors at all nonterminal primes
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
open Local.Good Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

/-- One unscaled section expansion, with the CM formal coordinates
at just the primes where the sharper estimate is needed. The only
local inputs at good primes are the smooth addition law, the residue
unit action and the [p] action on the smooth factors. -/
def RowData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧
      SmoothAddition P ∧ s.RowParameters M B p ι e P) ∧
    (¬p.val ∣ a.Q → p.val ≤ Y x → SmoothAddition P ∧ s.UnramifiedParameters M B p ι e P)

omit [IsGalois ℚ K] in
theorem fixedGeometry_of_rows (hp : p.val ∣ a.Q) (h : s.RowData M B p ι e L) :
    s.FixedGeometry M B p ι e L := by
  obtain ⟨T,hT,P,U,hU,hF,hf,_⟩ := h
  obtain ⟨hv,ha,hw⟩ := hf hp
  exact s.fixedGeometry_of_smooth M B p ι e L hU hv hF
    (s.integral_of_wildParameters M B p ι e P ha
      (s.wildParameters_of_rows M B p ι e P hw))

omit [IsGalois ℚ K] in
theorem goodGeometry_of_rows (hp : ¬p.val ∣ a.Q) (h : s.RowData M B p ι e L) :
    s.OrdinaryData M B p ι e L ∧ (p.val ≤ Y x → s.CartierData M B p ι e L) := by
  obtain ⟨T,hT,P,U,hU,hF,_,hg⟩ := h
  exact s.goodGeometry_of_units M B p ι e P hp hU hF (hg hp)
end Colmez.ChosenBottom.Stage
