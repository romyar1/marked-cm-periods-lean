import ColmezArithmetic.GoodWildAxis
import ColmezArithmetic.GoodUnified

/-!
# The unscaled local geometry from commuting formal endomorphisms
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

/-- On each axis the row lengths are the actual counts of CM lifts
along arithmetic Frobenius, and ram is the ramification index of
the corresponding local factor. -/
def WildParameters : Prop :=
  ∀ i, ∃ (h ram : ℕ) (d : ℕ → ℕ) (k : Fin h),
    (placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)).asIdeal.ramificationIdx ℤ = ram ∧
    (∀ n : ℕ, residueMarked (s.localType M) (s.label M (e i)) p (s.restricted M B p ι)
      (n+1) = d ((k.val+n+1) % h)) ∧ WildAxis P i ram d k

omit [IsGalois ℚ K] in
theorem fixedChart_of_wild (hv : s.SmoothSimilitudes M B p ι e P U)
    (ha : SmoothAddition P) (hw : s.WildParameters M B p ι e P) :
    s.FixedChart M B p ι e P U := by
  refine ⟨hv,ha,?_⟩
  intro i b hb
  obtain ⟨h,ram,d,k,hr,hd,H⟩ := hw i
  have he := residueRadius_eq_carry _ _ _ _ (Fin.pos k) k.val hr hd
  exact H.integral (hb.trans (congrArg (fun r : ℝ => (p.val : ℝ) ^ (-r)) he))

omit [IsGalois ℚ K] in
theorem unscaledData_of_charts {L : Local.Family I p.val}
    (hU : s.SmoothFrame M B p ι e P U) (hF : ∀ j, SmoothMatrix P U (L.F j))
    (hf : p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧
      SmoothAddition P ∧ s.WildParameters M B p ι e P)
    (hg : ¬p.val ∣ a.Q → p.val ≤ Y x → s.MarkedParameters M B p ι e P) :
    s.UnscaledData M B p ι e L := by
  refine ⟨T,inferInstance,P,U,hU,hF,?_,hg⟩
  intro hp
  obtain ⟨hv,ha,hw⟩ := hf hp
  exact s.fixedChart_of_wild M B p ι e P U hv ha hw
end Colmez.ChosenBottom.Stage
