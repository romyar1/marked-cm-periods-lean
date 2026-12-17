import ColmezArithmetic.GoodShift
import ColmezArithmetic.GoodLogarithm

/-!
# The good-prime Cartier bound from an actual marked logarithm chart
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

open MvPowerSeries Local.Good Local.Fixed Local.Ordinary

variable {I T : Type} [Fintype I] [Fintype T] (e : I ≃ InfinitePlace s.L)

def markedStep (i j : I) (d : ℕ) : Prop :=
  (padicPrimeLift p (s.restricted M B p ι)).frob ^ d • s.label M (e i) = s.label M (e j)

/-- The displayed shape of the local logarithm. In coordinates A the
formal exponential is the inverse of X + H. The remaining smooth
parameters can be arbitrary integral series in A. -/
def MarkedParameters (P : Parameters I T p.val) : Prop :=
  ∃ A H : I → MvPowerSeries I ℂ_[p.val], (∀ i, (A i).constantCoeff = 0) ∧
    (∀ i, A i + (H i).subst A = X i) ∧ LogShape (s.markedStep M B p ι e) H ∧
    ∀ j, ∃ G : MvPowerSeries I ℂ_[p.val], Integral G ∧ P.u j = G.subst A

omit [IsGalois ℚ K] in
theorem parameters_integral (hp : ¬p.val ∣ a.Q) {P : Parameters I T p.val}
    (h : s.MarkedParameters M B p ι e P) (t : I → ℂ_[p.val])
    (ht : ∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) (j : T) :
    Integral (rescale t (P.u j)) := by
  obtain ⟨A,H,ha,he,hh,hp'⟩ := h
  obtain ⟨G,hG,hg⟩ := hp' j
  have hi := integral_exponential ht (fun i => s.radius_nonneg M B p ι (e i))
    (fun i k _ hd hstep => s.radius_gain M B p ι (e i) (e k) hp hd hstep) ha he hh
  rw [hg,rescale_subst ha]
  exact integral_subst ⟨fun i => by simp [ha],hi⟩ hG

variable [DecidableEq I] (L : Local.Family I p.val)

/-- Original sections, one smooth frame and a marked logarithm.
No integral scale, local coefficient estimate, matrix interpolation
or CM character assumption is made here. -/
def MarkedData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    s.MarkedParameters M B p ι e P

omit [IsGalois ℚ K] [DecidableEq I] in
theorem cartierData_of_marked (hp : ¬p.val ∣ a.Q) (h : s.MarkedData M B p ι e L) :
    s.CartierData M B p ι e L := by
  obtain ⟨T,hT,P,U,hU,hF,hP⟩ := h
  exact s.cartierData_of_smooth M B p ι e L
    ⟨T,hT,P,U,hU,hF,s.parameters_integral M B p ι e hp hP⟩
end Colmez.ChosenBottom.Stage
