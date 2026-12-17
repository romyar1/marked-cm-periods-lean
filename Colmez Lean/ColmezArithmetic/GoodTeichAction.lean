import ColmezArithmetic.GoodSimpleActions
import ColmezArithmetic.GoodApproximate
import ColmezArithmetic.GoodResidueCompare
import ColmezArithmetic.GoodClosed

/-!
# The full Teichmüller actions from the integral CM action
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
open Local.Good Local.Ordinary MvPowerSeries Tate.FormalInverse Filter Topology

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L)

/-- The actual diagonal endomorphism of a CM integer. -/
def integerAction (z : 𝓞 s.L) (q : I) : ℂ_[p.val] := s.valueAt M B p ι (e q) z

omit [IsGalois ℚ K] in
theorem rowUnit_limit (i : I) {ζ : ℂ_[p.val]}
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)) :
    ∃ z : 𝓞 s.L, Tendsto (fun n : ℕ =>
        s.integerAction M B p ι e (z ^ ((p.val ^ s.rowHeight M B p ι e i) ^ n))) atTop
      (𝓝 (s.rowUnit M B p ι e i ζ)) := by
  let ψ := s.restricted M B p ι
  let φ := fun q => ψ.comp (s.label M (e q)).toRingHom
  apply approximate_unit p φ i rfl (s.rowHeight_pos M B p ι e i) hζ (s.rowUnit M B p ι e i ζ)
  · intro q t ht
    exact s.rowUnit_value M B p ι e i ζ t q (mem_filter.mpr
      ⟨mem_univ _,residueFiber_of_reduction p ψ (s.label M (e i)) (s.label M (e q)) t.val ht⟩)
  intro q hq
  have hn : ¬ ∃ t : Fin (s.rowHeight M B p ι e i), q ∈ s.frobeniusRow M B p ι e i t.val :=
    fun ⟨_,ht⟩ => hq (s.frobeniusRow_place M B p ι e i ht)
  rw [rowUnit,dite_eq_right hn]

variable {T : Type} [Fintype T] [DecidableEq I] [DecidableEq T] (P : Parameters I T p.val)

/-- The unscaled parameters are a chart in characteristic zero
and the CM integers act smoothly. -/
structure IntegerActions : Prop where
  tangent : ∃ J : Matrix I T ℂ_[p.val], J * jac P.u = 1 ∧ jac P.u * J = 1
  action : ∀ z : 𝓞 s.L, SmoothAction P (s.integerAction M B p ι e z)

omit [IsGalois ℚ K] in
theorem rowUnit_smooth (h : s.IntegerActions M B p ι e P) (i : I) {ζ : ℂ_[p.val]}
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)) :
    SmoothAction P (s.rowUnit M B p ι e i ζ) := by
  obtain ⟨J,hj,hj'⟩ := h.tangent
  obtain ⟨z,hz⟩ := s.rowUnit_limit M B p ι e i hζ
  exact smoothAction_of_closure J hj hj' (mem_closure_of_tendsto hz
    (Eventually.of_forall fun n => h.action _))

omit [IsGalois ℚ K] in
theorem residueActions_of_integers (h : s.IntegerActions M B p ι e P) :
    s.ResidueActions M B p ι e P := by
  refine ⟨h.tangent,fun i => ?_⟩
  obtain ⟨ζ,hζ⟩ := s.exists_row_root M B p ι e i
  exact ⟨ζ,hζ,s.rowUnit_smooth M B p ι e P h i hζ⟩
end Colmez.ChosenBottom.Stage
