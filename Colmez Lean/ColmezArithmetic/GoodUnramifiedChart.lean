import ColmezArithmetic.GoodUnramifiedAxis
import ColmezArithmetic.GoodWildSmooth

/-!
# The sharp bound from unramified smooth factors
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
open Local.Good Local.Ordinary Local.Fixed MvPowerSeries

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

/-- At unramified primes, only [p] and the residue units are required
on the formal factors. The sizes of the rows are determined by the
arithmetic Frobenius test, including across an imprimitive CM type. -/
def UnramifiedParameters : Prop :=
  ∀ i, ∃ (h : ℕ) (d : ℕ → ℕ) (k : Fin h),
    (∀ n : ℕ, residueMarked (s.localType M) (s.label M (e i)) p (s.restricted M B p ι)
      (n+1) = d ((k.val+n+1) % h)) ∧ UnramifiedAxis P i d k

omit [IsGalois ℚ K] in
theorem wildParameters_of_unramified (hp : ¬p.val ∣ a.Q)
    (H : s.UnramifiedParameters M B p ι e P) : s.WildParameters M B p ι e P := by
  intro i
  obtain ⟨h,d,k,hd,hk⟩ := H i
  exact ⟨h,1,d,k,s.good_unramified p _ hp,hd,
    hk.wild (s.row_card_le_one M B p ι e hp k hd)⟩

omit [IsGalois ℚ K] in
theorem goodGeometry_of_units (hp : ¬p.val ∣ a.Q) {U : MvPowerSeries I ℂ_[p.val]}
    {L : Local.Family I p.val}
    (hU : s.SmoothFrame M B p ι e P U) (hF : ∀ j, SmoothMatrix P U (L.F j))
    (h : p.val ≤ Y x → SmoothAddition P ∧ s.UnramifiedParameters M B p ι e P) :
    s.OrdinaryData M B p ι e L ∧ (p.val ≤ Y x → s.CartierData M B p ι e L) := by
  refine ⟨fun j => s.smoothExpansion_of_matrix M B p ι e hU (hF j),?_⟩
  intro hy
  obtain ⟨ha,hp'⟩ := h hy
  exact s.cartierData_of_wild M B p ι e P hU hF ha
    (s.wildParameters_of_unramified M B p ι e P hp hp')
end Colmez.ChosenBottom.Stage
