import ColmezArithmetic.GoodSchemeOperators
import ColmezArithmetic.GoodLawExp

/-!
# The exponential and invariant fields from the integral law on the chosen scheme chart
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

open Local.Good Local.Ordinary Local.SmoothChart Tate.FormalInverse MvPowerSeries
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (H : IntegralLaw (Fin B.n) p.val)

omit [IsGalois ℚ K] in
theorem exists_scheme_exponential :
    ∃ D : s.SchemeExponential M B p ι e, D.doubling = H.D ∧
      ∀ t, (H.add t).subst (triple D.u) = pull 1 1 0 (D.u t) := by
  obtain ⟨V,hV,hV'⟩ := s.originJacobian_inverse M B p ι e
  obtain ⟨u,hu,hj,he,ha⟩ := H.exists_exponential hV hV'
  let D : s.SchemeExponential M B p ι e :=
    ⟨u,hu,hj,fun t => (mem_iff _ _).mpr ⟨H.A t,ha t⟩⟩
  refine ⟨D,?_,ha⟩
  funext t
  apply integral_subst_injective hu (V := V) (by rw [hj,hV]) (by rw [hj,hV'])
  exact (D.doubling_spec t).trans (he t).symm

/-- The formal exponential supplied by the integral group law has
the specified tangent comparison, even at the primes of bad CM type. -/
def lawExponential : s.SchemeExponential M B p ι e :=
  (s.exists_scheme_exponential M B p ι e H).choose

omit [IsGalois ℚ K] in
theorem lawExponential_doubling : (s.lawExponential M B p ι e H).doubling = H.D :=
  (s.exists_scheme_exponential M B p ι e H).choose_spec.1

omit [IsGalois ℚ K] in
theorem lawExponential_add (t : Fin B.n) :
    (H.add t).subst (triple (s.lawExponential M B p ι e H).u) =
      pull 1 1 0 ((s.lawExponential M B p ι e H).u t) :=
  (s.exists_scheme_exponential M B p ι e H).choose_spec.2 t
end Colmez.ChosenBottom.Stage
