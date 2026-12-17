import ColmezArithmetic.RankFillingChart
import ColmezArithmetic.RankFillingSeed

/-!
# The pointwise series determines all translated Petersson coefficients

One expansion of a single column suffices. The scalar may be complex
and the coefficient comparison uses its squared absolute value.
No comparison of Gram matrices or of integrals enters as a hypothesis.

The reindexing and the last integral calculation adapt Axiom Math,
`New/Spanning/Unfolding/PoincareSeries.lean`, lines 823–859, revision
c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
-/

noncomputable section
open New New.Space New.Filling NumberField MeasureTheory Measure Complex
open scoped Classical InnerProductSpace

namespace Colmez.RankFilling.Chart
open RankChain
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {V : Space E ι ε} {𝔪 : Modulus E} {𝔰 : Shape} {S : Filling E 𝔰}
    {σ : S.ResidueGL →* GL ι 𝔪.ResidueRing} {a : GInf E ε → ℂ}
    (C : Chart S V 𝔪 σ) {P : Coordinates S →ₗ[ℂ] principalForms V 𝔪 a} {d : ℂ}

def seed (p : S.Classes × S.BesselCoord) : New.G E ε → ℂ :=
  classSeed (𝔪.levelOfSubgroup ⊥) (C.point p.1) (factor p ∘ C.real)

def Expansion (P : Coordinates S →ₗ[ℂ] principalForms V 𝔪 a) (d : ℂ) : Prop :=
  ∀ (p : S.Classes × S.BesselCoord) (g : New.G E ε),
    (P (.single p 1)).val g = d * ∑' γ : V.Γ, C.seed p (γ.val * g)

set_option maxHeartbeats 500000 in
theorem term_value (c : S.Classes) (q : S.Classes × S.BesselCoord) (k : S.ResidueGL)
    (x : GInf E ε) (γ : S.G E) :
    C.seed q ((C.rat γ⁻¹).val * ((x,C.point c) * (1,(New.Rows.liftMod (σ k)).val))) =
      if γ ∈ S.termsOver c k q.1 then factor q ((S.ratToInf γ)⁻¹ * C.real x) else 0 := by
  simp only [seed, classSeed, Prod.fst_mul, Prod.snd_mul, mul_one, Function.comp_apply,
    C.real_mul, map_inv S.ratToInf]
  simp only [Set.indicator, SetLike.mem_coe, C.term, Pi.one_apply, mul_ite, mul_one, mul_zero]

variable {C}

set_option maxHeartbeats 600000 in
theorem translated_value (h : C.Expansion P d) (c : S.Classes)
    (q : S.Classes × S.BesselCoord) (k : S.ResidueGL) (x : GInf E ε) :
    (principalAction V 𝔪 a (σ k) (P (.single q 1))).val (x,C.point c) =
      d * ∑' γ : ↥(Set.univ ∩ S.termsOver c k q.1),
        factor q ((S.ratToInf γ)⁻¹ * C.real x) := by
  rw [principalAction_apply, h, ← ((Equiv.inv (S.G E)).trans C.rat.toEquiv).tsum_eq]
  congr 1
  change (∑' γ : S.G E, C.seed q ((C.rat γ⁻¹).val *
    ((x,C.point c) * (1,(New.Rows.liftMod (σ k)).val)))) = _
  simp only [term_value]
  rw [← tsum_subtype_eq_of_support_subset (s := Set.univ ∩ S.termsOver c k q.1)]
  · exact tsum_congr fun γ ↦ ite_eq_left γ.property.2
  · exact fun γ hγ ↦ ⟨trivial, by_contra fun h' ↦ hγ (ite_eq_right h')⟩

variable [LocallyUnramifiedCM E] [S.IsAdmissible]

set_option maxHeartbeats 800000 in
theorem translated_inner (h : C.Expansion P d) (k : S.ResidueGL)
    (p q : S.Classes × S.BesselCoord) :
    ⟪principalAction V 𝔪 a (σ k) (P (.single q 1)), P (.single p 1)⟫_ℂ =
      (volume.real (𝔪.levelOfSubgroup (n := ι) ⊥ : Set (Gf E ι)) : ℂ) *
        (((‖d‖ ^ 2 : ℝ) : ℂ) * S.amplitudeSum .full .univ p.1 k q.1 (p.2,q.2)) := by
  have hB := C.measure.integrable_comp_of_integrable (factor_integrable p)
  rw [fold_column hB (C.point p.1) (h p)]
  have hscale : ((‖d‖ ^ 2 : ℝ) : ℂ) = d * star d := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [hscale, mul_assoc d (star d), mul_left_comm d,
    amplitude_integral, ← C.measure.integral_comp']
  congr 2
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, translated_value h, star_mul', tsum_star, ← tsum_mul_left,
    factor, besselKernel, ENNReal.toReal_mul, real_smul, ofReal_mul, RCLike.star_def, conj_ofReal]
  exact tsum_congr fun γ ↦ by ring

end Colmez.RankFilling.Chart
