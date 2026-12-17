import ColmezArithmetic.GoodOriginMap
import ColmezArithmetic.GoodLawData
import ColmezArithmetic.PeriodLattice

/-!
# The actual CM action on the local integral formal group
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.CMModel

open Local.Good Tate.FormalInverse MvPowerSeries
open scoped Matrix
attribute [local instance] periodPrime

variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)

omit [IsCMField E] in
theorem integral_law_map (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
    (h : B.Eigenchart) (z : 𝓞 E) :
    ∃ F : Fin B.n → MvPowerSeries (Fin B.n) (valRingCp p.val),
      (∀ t, (F t).constantCoeff = 0) ∧
      (∀ t, ((B.C.groupLaw p ι).D t).subst F = (F t).subst (B.C.groupLaw p ι).D) ∧
      ∀ m : B.C.lattice, (jac F).map (valRingCp p.val).subtype *ᵥ
        B.C.originValue p ι (B.C.integralOrigin p ι) m =
          B.C.originValue p ι (B.C.integralOrigin p ι)
            (New.Colmez.latticeAction (fun k => integralLabel (B.φ.comp (B.τ k)))
              B.C.lattice B.frame.stable z m) := by
  let := B.isogeny.action
  let d := fun i => B.φ (B.τ i z.val)
  have hd : B.isogeny.m z = Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact B.isogeny.label z i
    rw [Matrix.diagonal_apply_ne _ hij]
    exact h z i j hij
  exact (B.C.integralOrigin p ι).exists_lattice_map B.isogeny.hC z hd
    (fun m => New.Colmez.latticeAction (fun k => integralLabel (B.φ.comp (B.τ k)))
      B.C.lattice B.frame.stable z m) (fun _ => rfl)

end Colmez.CMModel

namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

omit [IsGalois ℚ K] in
theorem lawOperator_of_eigen (h : B.Eigenchart) (z : 𝓞 s.L) :
    s.LawOperator M B p ι (B.C.groupLaw p ι) z :=
  B.integral_law_map p ι h z

end Colmez.ChosenBottom.Stage
