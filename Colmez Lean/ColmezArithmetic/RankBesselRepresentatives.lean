import ColmezArithmetic.RankBesselCutoff
import ColmezArithmetic.RankBesselIntegral

/-!
# The actual finite set of Bessel classes

Cocompactness modulo rational points gives finitely many classes
at every open finite level. The finiteness argument adapts Axiom
Math, `Lib/Adelic/Reduction/DefiniteClassSums.lean`, lines 179–192,
revision c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
-/

noncomputable section
open New New.Space New.Grading MeasureTheory Measure
open scoped Classical

namespace Colmez.RankChain
variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (J : Subgroup (Gf E ι))

def besselRight : Subgroup Y.besselGroup :=
  J.comap ((MonoidHom.snd (GInf E ε) (Gf E ι)).comp Y.besselGroup.subtype)

abbrev BesselClasses := DoubleCoset.Quotient (besselRat Y : Set Y.besselGroup) (besselRight Y J)

def besselPoint (c : BesselClasses Y J) : Y.besselFin :=
  ⟨c.out.val.2, Y.snd_mem_besselFin c.out.prop⟩

theorem bessel_reps : BesselReps Y J (besselPoint Y J) where
  cover a := by
    let r := Y.besselProdEquiv (1,a)
    let c := DoubleCoset.mk (besselRat Y) (besselRight Y J) r
    obtain ⟨γ,hγ,k,hk,h⟩ := DoubleCoset.mk_out_eq_mul (besselRat Y) (besselRight Y J) r
    refine ⟨⟨γ,hγ⟩,c,?_⟩
    change c.out.val.2⁻¹ * (γ.val.2 * r.val.2) ∈ J
    change c.out = γ * r * k at h
    rw [h, Subgroup.coe_mul, Subgroup.coe_mul, Prod.snd_mul, Prod.snd_mul,
      mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact J.inv_mem hk
  separate c d γ h := by
    have hk : c.out⁻¹ * γ.val * d.out ∈ besselRight Y J := h
    rw [← DoubleCoset.out_eq' c, ← DoubleCoset.out_eq' d]
    exact DoubleCoset.eq.mpr ⟨γ.val⁻¹, inv_mem γ.prop, _, hk, by group⟩

variable [Fintype X] [IsLevel J]

instance finite_bessel_classes : Finite (BesselClasses Y J) := by
  let K := besselRight Y J
  have hK : IsOpen (K : Set Y.besselGroup) :=
    (IsLevel.isOpen (K := J)).preimage (continuous_snd.comp continuous_subtype_val)
  have : DiscreteTopology (Y.besselGroup ⧸ K) := QuotientGroup.discreteTopology hK
  obtain ⟨C,hC,hcover⟩ := Y.isCocompact_ratBessel
  have hfin : ((↑) '' C : Set (Y.besselGroup ⧸ K)).Finite :=
    (hC.image continuous_quotient_mk').finite_of_discrete
  refine hfin.of_surjective (fun c ↦ DoubleCoset.mk (besselRat Y) K c.val.out)
    (Quot.ind fun g ↦ ?_)
  obtain ⟨γ,hγ,hγg⟩ := hcover g
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul K (γ * g)
  have he : DoubleCoset.mk (besselRat Y) K g =
      DoubleCoset.mk (besselRat Y) K (⟦γ * g⟧ : Y.besselGroup ⧸ K).out :=
    DoubleCoset.eq.mpr ⟨γ,hγ,k,k.prop,hk⟩
  exact ⟨⟨γ * g, γ * g, hγg, rfl⟩,he.symm⟩

noncomputable instance bessel_fintype : Fintype (BesselClasses Y J) :=
  Fintype.ofFinite _

omit [Fintype X] in
def besselCutoff (c : BesselClasses Y J) : GInf E ε → ENNReal :=
  (exists_bessel_cutoff Y J (besselPoint Y J c)).choose

omit [Fintype X] in
theorem besselCutoff_measurable (c : BesselClasses Y J) : Measurable (besselCutoff Y J c) :=
  (exists_bessel_cutoff Y J (besselPoint Y J c)).choose_spec.1

omit [Fintype X] in
theorem besselCutoff_sum (c : BesselClasses Y J) (x : GInf E ε) :
    ∑' γ : besselStab Y J (besselPoint Y J c), besselCutoff Y J c (γ.val.val.val.1 * x) = 1 :=
  (exists_bessel_cutoff Y J (besselPoint Y J c)).choose_spec.2 x

theorem canonical_bessel_partition :
    IsCutoff (count : Measure (besselRat Y))
      fun r : Y.besselGroup ↦ ∑ c, classWeight Y J (besselPoint Y J) (besselCutoff Y J) c r :=
  bessel_partition Y J _ _ (bessel_reps Y J) (besselCutoff_measurable Y J) (besselCutoff_sum Y J)

end Colmez.RankChain
