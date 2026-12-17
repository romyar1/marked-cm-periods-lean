import ColmezArithmetic.GoodPoincareFrame

/-!
# The Poincaré comparison for any integral CM similitude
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

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem integer_bounded (v : 𝓞 s.L) : Bounded (s.integerAction M B p ι e v) := by
  intro i
  rw [integerAction,valueAt,PadicComplex.norm_extends]
  exact norm_le_one_of_isIntegral ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom) v.property

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem integer_norm {v : 𝓞 s.L} {n : ℕ} (h : v * star v = (n : 𝓞 s.L)) :
    (fun i => s.dualValueAt M B p ι (e i) v) * s.integerAction M B p ι e v = n := by
  funext i
  let ρ : 𝓞 s.L →+* ℂ_[p.val] :=
    (UniformSpace.Completion.coeRingHom.comp ((s.restricted M B p ι).comp
      (s.label M (e i)).toRingHom)).comp (algebraMap (𝓞 s.L) s.L)
  change ρ (star v) * ρ v = n
  rw [mul_comm,← map_mul,h,map_natCast]

omit [IsGalois ℚ K] in
theorem poincare_integer (hB : B.Eigenchart) {U : MvPowerSeries I ℂ_[p.val]}
    (h : s.PoincareFrame M B p ι e U) {v : 𝓞 s.L} {n : ℕ} (hv : v * star v = n) :
    SmoothRatio (s.modelParameters M B p ι e) (rescale (s.integerAction M B p ι e v) U)
      (U ^ n) := by
  let P := s.modelParameters M B p ι e
  have ho := s.modelIntegerActions M B p ι e hB
  have ha : SmoothAddition P := (s.lawExponential M B p ι e (B.C.groupLaw p ι)).smooth
  have hs (z : 𝓞 a.F) : SmoothAction P (s.bottomAction M B p ι e z) :=
    (s.bottom_action_values M B p ι e z).1 ▸ ho.action (s.bottomScalar z)
  exact smooth_refined_similitude h.normalized h.cube ha
    (s.bottom_action_bounded M B p ι e _) (hs _) (s.poincare_refinement M B p ι e h)
    (s.integer_bounded M B p ι e v) (ho.action v) (h.rosati v) (s.integer_norm M B p ι e hv)

end Colmez.ChosenBottom.Stage
