import ColmezArithmetic.RankTestPull
import Lib.Adelic.QuotientMeasure.UnfoldingInStages

/-!
# Changing Bessel coordinates across different sets of row labels

The quotient measures can use different cutoffs. Their comparison
factor is determined by testing against the constant function.
The proof adapts Axiom Math,
`New/Spanning/Unfolding/PeriodMapConjugation.lean`, lines 14–30
and 338–365 at revision c578e9b1 under Apache 2.0.
See `third_party/erh-totally-real`.
-/

noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Measure
open scoped Classical

namespace Colmez.RankChain
variable {E ι ι' X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
    {a : GInf E ε → ℂ} {a' : GInf E ε' → ℂ}
    {J : Subgroup (Gf E ι)} {J' : Subgroup (Gf E ι')}
    {N N' : E} {s s' : ℕ}
    {D : TestChange V V' a a' J J'} {Y : Grading V N X s} {Y' : Grading V' N' X s'}

def besselRatio (Y : Grading V N X s) (Y' : Grading V' N' X s') : ℝ :=
  Y.besselMeasure.real Set.univ / Y'.besselMeasure.real Set.univ

theorem besselRatio_pos (Y : Grading V N X s) (Y' : Grading V' N' X s') :
    0 < besselRatio Y Y' := div_pos measureReal_univ_pos measureReal_univ_pos

variable [WeilData E]

structure BesselChange (D : TestChange V V' a a' J J')
    (Y : Grading V N X s) (Y' : Grading V' N' X s') where
  map : Y.besselGroup →* Y'.besselGroup
  onto : Function.Surjective map
  coe : ∀ r, (map r).val = D.map r.val
  levi : ∀ r, Y'.leviPart (map r) = Y.leviPart r
  character : ∀ r, Y'.unipotentChar ((map r).val * (Y'.inclX (Y'.leviPart (map r)))⁻¹) =
    Y.unipotentChar (r.val * (Y.inclX (Y.leviPart r))⁻¹)

namespace BesselChange
variable (C : BesselChange D Y Y')

theorem continuous : Continuous C.map := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def, C.coe]
  exact D.cont.comp continuous_subtype_val

theorem rational : Y.ratBessel.subgroupOf Y.besselGroup ≤
    (Y'.ratBessel.subgroupOf Y'.besselGroup).comap C.map := by
  intro r hr
  refine ⟨?_, (C.map r).prop⟩
  change (C.map r).val ∈ V'.Γ
  rw [C.coe]
  exact D.rational r.val hr.1

theorem integral (F : Y'.besselGroup → ℂ) (hF : Measurable F)
    (hinv : (Y'.ratBessel.subgroupOf Y'.besselGroup).FixesLeft F) :
    ∫ r, F (C.map r) ∂Y.besselMeasure = besselRatio Y Y' • ∫ r, F r ∂Y'.besselMeasure := by
  obtain ⟨c,hq⟩ := exists_integral_comp_quotMeasure_eq_smul (V := ℂ)
    (Γ := Y'.ratBessel.subgroupOf Y'.besselGroup)
    (Y.ratBessel.subgroupOf Y.besselGroup) haar haar C.continuous C.onto C.rational
  have hvol := hq (fun _ ↦ (1 : ℂ)) measurable_const (fun _ _ _ ↦ rfl)
  have hv : Y.besselMeasure.real Set.univ = c * Y'.besselMeasure.real Set.univ := by
    simpa [besselMeasure, integral_const, Complex.real_smul, ← Complex.ofReal_mul] using
      congrArg Complex.re hvol
  rw [besselRatio, (div_eq_iff measureReal_univ_ne_zero).mpr hv]
  exact hq F hF hinv

variable {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm X κ e)

theorem source (r : Y.besselGroup) : Y'.sourceFn t φ (C.map r) = Y.sourceFn t φ r :=
  congrArg₂ (· * ·) (C.character r) (congrArg (algFormCoeff 1 t φ) (C.levi r))

variable [IsLevel J]

include C in
set_option maxHeartbeats 750000 in
theorem period (hs : Odd s') (g : GInf E ε) (w : levelSpace (V'.formRep a') J') :
    (∫ r : Y.besselGroup, Y.sourceFn t φ r * star ((D.pull w).val (r.val * (g,1)))
      ∂Y.besselMeasure) =
    (besselRatio Y Y' : ℂ) * ∫ r : Y'.besselGroup, Y'.sourceFn t φ r *
      star (w.val (r.val * (D.arch g,1))) ∂Y'.besselMeasure := by
  let F (r : Y'.besselGroup) := Y'.sourceFn t φ r * star (w.val (r.val * (D.arch g,1)))
  have hw := Y'.isEquivariant_sourceFn hs t φ
  have hy := w.val.prop.toIsAutomorphic.conj
  have hcont : Continuous F := hw.continuous.mul (hy.continuous.comp (by fun_prop))
  have hinv : (Y'.ratBessel.subgroupOf Y'.besselGroup).FixesLeft F := by
    intro γ hγ r
    have hr : γ.val ∈ V'.Γ := hγ.1
    unfold F
    rw [hw.rat_mul γ hr, Subgroup.coe_mul, mul_assoc]
    exact congrArg (Y'.sourceFn t φ r * ·) (hy.rat_mul γ.val hr _)
  have h := C.integral F hcont.measurable hinv
  rw [Complex.real_smul] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [F, C.source, C.coe, TestChange.pull_apply, map_mul, D.real]

end BesselChange
end Colmez.RankChain
