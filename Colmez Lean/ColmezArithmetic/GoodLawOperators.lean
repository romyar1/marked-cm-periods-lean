import ColmezArithmetic.GoodSchemeLaw

/-!
# The CM endomorphism test before taking logarithmic coordinates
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

open Local.Good Local.Ordinary Tate.FormalInverse MvPowerSeries
open scoped Matrix

variable (H : IntegralLaw (Fin B.n) p.val)

/-- An integral formal map commuting with the given multiplication
by two and inducing the CM action on the Lie lattice. This condition
does not involve a formal exponential or a choice of Lie-variable order. -/
def LawOperator (z : 𝓞 s.L) : Prop :=
  ∃ F : Fin B.n → MvPowerSeries (Fin B.n) (valRingCp p.val),
    (∀ t, (F t).constantCoeff = 0) ∧
    (∀ t, (H.D t).subst F = (F t).subst H.D) ∧
    ∀ m : B.C.lattice, (jac F).map (valRingCp p.val).subtype *ᵥ
      B.C.originValue p ι (B.C.integralOrigin p ι) m =
        B.C.originValue p ι (B.C.integralOrigin p ι)
          (New.Colmez.latticeAction (fun k => integralLabel (B.φ.comp (B.τ k)))
            B.C.lattice B.frame.stable z m)

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

omit [IsGalois ℚ K] in
theorem basisActions_of_law (h : ∀ i, s.LawOperator M B p ι H (RingOfIntegers.basis s.L i)) :
    s.BasisActions M B p ι e (s.lawExponential M B p ι e H).parameters := by
  apply SchemeExponential.basisActions
  intro i
  unfold SchemeExponential.Operator
  rw [s.lawExponential_doubling]
  exact h i
end Colmez.ChosenBottom.Stage
