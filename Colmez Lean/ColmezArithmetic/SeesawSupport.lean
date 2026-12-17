import ColmezArithmetic.SeesawCosets
import Lib.Weil.Periods.LatticeBounds

/-!
# The empty exceptional set in the adelic support argument

The lattice-bounds theorem gives representatives supported on the specified
places and their conjugates. For the trivial twist this leaves only the
identity. We deduce the support required by coset integration, and prove
the remaining analytic hypotheses for a single unfolded integrand.
-/

noncomputable section

open New New.Grading New.Space MeasureTheory Subgroup Pointwise Valued

namespace Colmez.Seesaw

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- If the twist is a unit at every place, a bounded Bessel orbit meets
the full integral compact. The field and grading are arbitrary. -/
theorem compact_of_bounded [LocallyUnramifiedCM E] {k : ℕ} {q : (𝔸f E)ˣ}
    (hq : ∀ w : FinPlace E, v (q.val w) = 1) {x : Gf E ι}
    (hx : Y.HasBoundedOrbit q.val k x) :
    ∃ r : Y.besselFin, (r : Gf E ι)⁻¹ * x ∈ stdLevel E ι := by
  obtain ⟨T, _, hs, ht⟩ := Y.exists_finite_representatives (Q := ∅) q k (fun w _ ↦ hq w)
  obtain ⟨r, hr, t, ht', z, hz, he⟩ := ht x hx
  have ht1 : t = 1 := Gf.eq_of_supportedOn (hs ht') (one_mem _) (by simp)
  refine ⟨(⟨r, hr⟩ : Y.besselFin)⁻¹, ?_⟩
  change r⁻¹⁻¹ * x ∈ stdLevel E ι
  change t * z = r * x at he
  rw [inv_inv, ← he, ht1, one_mul]
  exact hz

/-- At an odd string the equivariance law recovers every Bessel value
from the definite block. In particular, vanishing there suffices. -/
theorem vanish_of_levi [WeilData E] (ho : Odd s) {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    (hv : ∀ g : G E (1 : X → ℤˣ), W ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩ = 0)
    (γ : Y.besselGroup) : W γ = 0 := by
  obtain ⟨r, hr⟩ := γ
  obtain ⟨u, hu, g, rfl⟩ := Y.exists_unipotent_mul_inclX hr
  exact (hW.unipotent_mul ⟨u, Y.unipotent_le_besselGroup hu⟩ (Y.hasDegreeGe_two_of_odd ho hu)
    ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩).trans (by rw [hv, mul_zero])

variable {ι' X' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype X'] [DecidableEq X']
    {ε' : ι' → ℤˣ} {V' : Space E ι' ε'} (Y' : Grading V' N X' (s - 1)) [WeilData E]
    (α : ∀ (n : Type) [Fintype n], AutChar E) (Φ : 𝒮 (V.hom V')) {W : Y.besselGroup → ℂ}

/-- The analytic hypotheses of the coset formula follow from equivariance
of the incoming coefficient and automorphy and rapid decay of the test.
The datum may already have been translated by any outer point. -/
theorem unfolded_integrand (hW : Y.IsEquivariant W) {z : G E ε' → ℂ}
    (hz : V'.IsAutomorphic z) (hrapid : V'.IsRapid z) :
    let f := fun g ↦ Y.unfoldStep Y' α Φ W g * z g
    Measurable f ∧ Y'.ratBessel.FixesLeft f ∧ Integrable f Y'.ratBessel.quotMeasure := by
  intro f
  have hc : Continuous (Y.unfoldStep Y' α Φ W) := continuous_unfoldStep hW
  have hr : Y'.ratBessel.FixesLeft (Y.unfoldStep Y' α Φ W) := unfoldStep_rat_mul
  refine ⟨(hc.mul hz.continuous).measurable, ?_,
    (integral_besselGroup_unfold Y' α Φ hW hz hrapid).1⟩
  intro γ hγ g
  simp only [f, hr γ hγ, hz.rat_mul γ hγ.1]

/-- One simultaneous constant for all Schwartz data, all incoming
coefficients and all terminal tests satisfying the geometric orbit bound
and the period factorization. -/
theorem unfolded_coset_sum (a : GInf E ε' → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup (Gf E ι')} [IsLevel J] {T : Finset (Gf E ι' ⧸ J)}
      (_hT : ∀ g : Gf E ι', (g : Gf E ι' ⧸ J) ∈ T ↔ g ∈ stdLevel E ι')
      (α' : ∀ (n : Type) [Fintype n], AutChar E) (Ψ : 𝒮 (V.hom V'))
      {W' : Y.besselGroup → ℂ} (_hW : Y.IsEquivariant W') {z : G E ε' → ℂ}
      (_hz : V'.IsAutomorphic z) (_hrapid : V'.IsRapid z)
      (k : ℕ) (_hs : ∀ g, Y.unfoldStep Y' α' Ψ W' g ≠ 0 → Y'.HasBoundedOrbit 1 k g.2)
      (b : Gf E ι' ⧸ J → ℂ)
      (_hp : ∀ t : G E ε', ↑t.2 ∈ T →
        ∫ r : Y'.besselGroup, Y.unfoldStep Y' α' Ψ W' (r * t) * z (r * t) ∂Y'.besselMeasure =
          stdLevelIndex J * (a t.1 * b t.2)),
      ∫ g, Y.unfoldStep Y' α' Ψ W' g * z g ∂Y'.ratBessel.quotMeasure =
        κ * ∑ t ∈ T, b t := by
  obtain ⟨κ, hκ⟩ := adelic_coset_sum Y' (stdLevel E ι') a
  refine ⟨κ, ?_⟩
  intro J _ T hT α' Ψ W' hW z hz hrapid k hs b hp
  obtain ⟨hm, hr, hi⟩ := unfolded_integrand Y Y' α' Ψ hW hz hrapid
  refine hκ hT b hm hr hi ?_ hp
  intro g hg
  exact compact_of_bounded Y' (q := 1) (by simp) (hs g (left_ne_zero_of_mul hg))

end Colmez.Seesaw
