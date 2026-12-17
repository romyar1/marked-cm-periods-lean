import Colmez.SeesawCosets
import Colmez.SeesawCut
import New.UpperBound.Seesaw.IntegralAsCosetSum
import Lib.Weil.Periods.Unfolding

/-!
# The adelic integration steps of the seesaw comparison

Here the Bessel subgroup, Haar measures, rational quotient, Schwartz space,
theta kernel and Weil action are those of Axiom Math. On the image of the
integral compact the covering degree is one. We use this to deduce the
single-stage rule of `Colmez.Seesaw.descend` from orbit support, rational
invariance and integrability. We also translate the Schwartz datum in
the one-step unfolding, retaining the level index and the new integrability
assertion. No compact support restriction on the translating point occurs.
-/

noncomputable section

open New New.Seesaw New.Space New.Grading MeasureTheory Subgroup QuotientGroup MulAction

namespace Colmez.Seesaw

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- Every adelic level gives a finite cut at the integral compact. -/
theorem adelic_cut (J : Subgroup (Gf E ι)) [hJ : IsLevel J] :
    ∃ T : Finset (Gf E ι ⧸ J), ∀ g : Gf E ι, (g : Gf E ι ⧸ J) ∈ T ↔ g ∈ stdLevel E ι := by
  have : Finite (stdLevel E ι ⧸ J.subgroupOf (stdLevel E ι)) :=
    Nat.finite_of_card_ne_zero (isCompact_stdLevel.relIndex_ne_zero hJ.isOpen)
  exact exists_compact_cut hJ.le

/-- The integration constant is chosen independently even of the finer
level. The geometric support assumption is membership in the orbit of
the compact under the finite Bessel subgroup. -/
theorem adelic_coset_sum (A : Subgroup (Gf E ι)) [IsLevel A] (a : GInf E ε → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup (Gf E ι)} [IsLevel J] {T : Finset (Gf E ι ⧸ J)}
      (_hT : ∀ g : Gf E ι, (g : Gf E ι ⧸ J) ∈ T ↔ g ∈ A)
      {f : G E ε → ℂ} (b : Gf E ι ⧸ J → ℂ) (_hm : Measurable f)
      (_hr : Y.ratBessel.FixesLeft f) (_hi : Integrable f Y.ratBessel.quotMeasure)
      (_hs : ∀ g : G E ε, f g ≠ 0 → ∃ r : Y.besselFin, (r : Gf E ι)⁻¹ * g.2 ∈ A)
      (_hp : ∀ t : G E ε, ↑t.2 ∈ T → ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure =
        stdLevelIndex J * (a t.1 * b t.2)),
      ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure = κ * ∑ t ∈ T, b t := by
  obtain ⟨κ, hκ⟩ := exists_integral_eq_sum_over_cut (Y := Y) A a
  refine ⟨κ, ?_⟩
  intro J _ T hT f b hm hr hi hs hp
  have hmass (t : Gf E ι ⧸ J) (ht : t ∈ T) : coverMultiplicity Y.besselFin A T t = 1 :=
    compact_cut_multiplicity Y.besselFin hT ht
  have hcover (g : G E ε) (hg : f g ≠ 0) : coverMultiplicity Y.besselFin A T g.2 ≠ 0 := by
    obtain ⟨r, h⟩ := hs g hg
    have ht : r⁻¹ • (g.2 : Gf E ι ⧸ J) ∈ T := (hT _).mpr h
    have he := hmass _ ht
    rw [coverMultiplicity_smul] at he
    rw [he]
    exact one_ne_zero
  rw [hκ b hm hr hi (compact_cut_stable hT) hcover hp]
  exact congrArg (κ * ·) (Finset.sum_congr rfl fun t ht ↦ by simp [hmass _ ht])

/-- A stage of the dependent chain, with real parameters pulled back to
the group at infinity and the finite parameters indexed by its cosets. -/
theorem cosetRule_of_adelic
    {R F : ℕ → Type*} {U Z : Type*} [AddCommGroup U] [Module ℂ U]
    (Ω : ∀ j, Finset (F j)) (index : ℕ → ℂ)
    (I : ℕ → (∀ k, R k) → (∀ k, F k) → U → Z → ℂ)
    (fiber : ∀ j, (∀ k, R k) → (∀ k, F k) → U → Z → R j → F j → ℂ)
    (P : Submodule ℂ U) (j : ℕ) (A J : Subgroup (Gf E ι)) [IsLevel A] [IsLevel J]
    (T : Finset (Gf E ι ⧸ J)) (hT : ∀ g : Gf E ι, (g : Gf E ι ⧸ J) ∈ T ↔ g ∈ A)
    (re : GInf E ε → R j) (fin : (Gf E ι ⧸ J) ≃ F j) (hΩ : ∀ t, t ∈ T ↔ fin t ∈ Ω j)
    (hindex : index j = (stdLevelIndex J : ℂ))
    (f : (∀ k, R k) → (∀ k, F k) → U → Z → G E ε → ℂ)
    (h : ∀ ξ y φ, φ ∈ P → ∀ z, Measurable (f ξ y φ z) ∧
      Y.ratBessel.FixesLeft (f ξ y φ z) ∧ Integrable (f ξ y φ z) Y.ratBessel.quotMeasure ∧
      (∀ g : G E ε, f ξ y φ z g ≠ 0 → ∃ r : Y.besselFin, (r : Gf E ι)⁻¹ * g.2 ∈ A) ∧
      I j ξ y φ z = (∫ g, f ξ y φ z g ∂Y.ratBessel.quotMeasure) ∧
      ∀ t : G E ε, ↑t.2 ∈ T →
        (∫ r : Y.besselGroup, f ξ y φ z (r * t) ∂Y.besselMeasure) =
          fiber j ξ y φ z (re t.1) (fin t.2)) :
    CosetRule Ω index I fiber P j := by
  intro a
  obtain ⟨κ, hκ⟩ := adelic_coset_sum Y A (a ∘ re)
  refine ⟨κ, ?_⟩
  intro ξ y φ hφ z b hb
  obtain ⟨hm, hr, hi, hs, hI, hF⟩ := h ξ y φ hφ z
  rw [hI]
  refine (hκ hT (b ∘ fin) hm hr hi hs ?_).trans ?_
  · intro t ht
    rw [hF t ht, hb _ _ ((hΩ _).mp ht), hindex]
    rfl
  · exact congrArg (κ * ·) (Finset.sum_equiv fin hΩ fun _ _ ↦ rfl)

section Unfold

variable {ι' X' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype X'] [DecidableEq X']
    {ε' : ι' → ℤˣ} {V' : Space E ι' ε'} (Y' : Grading V' N X' (s - 1)) [WeilData E]
    (α : ∀ (n : Type) [Fintype n], AutChar E) (Φ : 𝒮 (V.hom V')) {W : Y.besselGroup → ℂ}

/-- The translated one-step period formula with the scalar of the
transposed lift. It holds for every translation, before any cut. -/
theorem unfold_translated (t : G E ε) (I : ℂ) (hW : Y.IsEquivariant W) {z : G E ε' → ℂ}
    (hz : V'.IsAutomorphic z) (hrapid : V'.IsRapid z) :
    Integrable (fun h ↦ Y.unfoldStep Y' α (twistedPairWeil α (t, 1) Φ) W h * z h)
      Y'.ratBessel.quotMeasure ∧
    ∫ r : Y.besselGroup, W r * (I * ∫ h : G E ε',
        θ (V.hom V') (twistedPairWeil α (r.1 * t, h) Φ) * z h ∂V'.quotMeasure)
      ∂Y.besselMeasure =
    I * ∫ h : G E ε', Y.unfoldStep Y' α (twistedPairWeil α (t, 1) Φ) W h * z h
      ∂Y'.ratBessel.quotMeasure := by
  have hm (g : G E ε) (h : G E ε') :
      twistedPairWeil α (g, h) (twistedPairWeil α (t, 1) Φ) =
        twistedPairWeil α (g * t, h) Φ := by
    rw [rep_apply_apply, Prod.mk_mul_mk, mul_one]
  obtain ⟨hint, hstep⟩ := integral_besselGroup_unfold Y' α (twistedPairWeil α (t, 1) Φ)
    hW hz hrapid
  refine ⟨hint, ?_⟩
  rw [← hstep, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [hm]
  exact mul_left_comm _ _ _

end Unfold

end Colmez.Seesaw
