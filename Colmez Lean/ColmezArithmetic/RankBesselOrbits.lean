import ColmezArithmetic.RankBesselClasses

/-!
# From double cosets to a rational partition of unity

Adapted from Axiom Math, `New/Spanning/Unfolding/SeriesPeriod.lean`,
lines 506–551 at revision c578e9b1, under Apache 2.0. See
`third_party/erh-totally-real`. Here the stabilizer is defined
directly by the finite double coset, for an arbitrary grading.
-/

noncomputable section
open New New.Space New.Grading MeasureTheory Measure
open scoped Classical

namespace Colmez.RankChain
variable {E ι X C : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (J : Subgroup (Gf E ι)) (u : C → Y.besselFin)

abbrev besselRat := Y.ratBessel.subgroupOf Y.besselGroup

def besselStab (a : Y.besselFin) : Subgroup (besselRat Y) where
  carrier := {γ | a.val⁻¹ * γ.val.val.2 * a.val ∈ J}
  one_mem' := by change a.val⁻¹ * 1 * a.val ∈ J; simp
  mul_mem' {γ δ} hγ hδ := by
    change a.val⁻¹ * (γ.val.val.2 * δ.val.val.2) * a.val ∈ J
    simpa only [mul_assoc, mul_inv_cancel_left] using
      J.mul_mem (show a.val⁻¹ * γ.val.val.2 * a.val ∈ J from hγ)
        (show a.val⁻¹ * δ.val.val.2 * a.val ∈ J from hδ)
  inv_mem' {γ} hγ := by
    change a.val⁻¹ * γ.val.val.2⁻¹ * a.val ∈ J
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using
      J.inv_mem (show a.val⁻¹ * γ.val.val.2 * a.val ∈ J from hγ)

structure BesselReps : Prop where
  cover : ∀ a : Y.besselFin, ∃ γ : besselRat Y, ∃ c,
    (u c).val⁻¹ * (γ.val.val.2 * a.val) ∈ J
  separate : ∀ c d (γ : besselRat Y), (u c).val⁻¹ * γ.val.val.2 * (u d).val ∈ J → c = d

variable [IsLevel J] [Fintype C] (β : C → GInf E ε → ENNReal)

set_option maxHeartbeats 900000 in
theorem bessel_partition (hreps : BesselReps Y J u) (hβ : ∀ c, Measurable (β c))
    (hpart : ∀ c (x : GInf E ε),
      ∑' γ : besselStab Y J (u c), β c (γ.val.val.val.1 * x) = 1) :
    IsCutoff (count : Measure (besselRat Y))
      fun r : Y.besselGroup ↦ ∑ c, classWeight Y J u β c r := by
  have hmeas (c : C) : Measurable (classWeight Y J u β c) :=
    Measurable.indicator ((hβ c).comp (measurable_fst.comp measurable_subtype_coe))
      ((IsLevel.isOpen (K := J)).preimage_of_continuous.measurableSet)
  refine ⟨Finset.measurable_fun_sum _ fun c _ ↦ hmeas c, fun r ↦ ?_⟩
  rw [lintegral_count]
  wlog hr : ∃ d, (u d).val⁻¹ * r.val.2 ∈ J generalizing r with hmove
  · obtain ⟨γ,d,hd⟩ := hreps.cover ⟨r.val.2, Y.snd_mem_besselFin r.prop⟩
    rw [← (Equiv.mulRight γ).tsum_eq]
    simpa only [Equiv.coe_mulRight, mul_smul] using hmove (γ • r) ⟨d,hd⟩
  obtain ⟨d,hd⟩ := hr
  have iff_mem (c : C) (γ : besselRat Y) :
      (u c).val⁻¹ * (γ • r).val.2 ∈ J ↔ (u c).val⁻¹ * γ.val.val.2 * (u d).val ∈ J := by
    change (u c).val⁻¹ * (γ.val.val.2 * r.val.2) ∈ J ↔ _
    constructor
    · intro h
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using J.mul_mem h (J.inv_mem hd)
    · intro h
      simpa only [mul_assoc, mul_inv_cancel_left] using J.mul_mem h hd
  have hterm (γ : besselRat Y) (c : C) (h : classWeight Y J u β c (γ • r) ≠ 0) :
      c = d ∧ γ ∈ besselStab Y J (u d) := by
    have hh := (iff_mem c γ).mp (by_contra fun hn ↦ h (ite_eq_right hn))
    obtain rfl := hreps.separate c d γ hh
    exact ⟨rfl,hh⟩
  have hinj : Function.Injective (fun γ : besselStab Y J (u d) ↦ γ.val) :=
    Subtype.val_injective
  calc
    _ = ∑' γ : besselRat Y, classWeight Y J u β d (γ • r) :=
      tsum_congr fun γ ↦ Fintype.sum_eq_single d fun c hc ↦
        by_contra fun h ↦ hc (hterm γ c h).1
    _ = ∑' γ : besselStab Y J (u d), classWeight Y J u β d (γ.val • r) :=
      (hinj.tsum_eq fun γ hγ ↦ ⟨⟨γ,(hterm γ d hγ).2⟩,rfl⟩).symm
    _ = 1 := (tsum_congr fun γ : besselStab Y J (u d) ↦ show
      classWeight Y J u β d (γ.val • r) = β d (γ.val.val.val.1 * r.val.1) from
        ite_eq_left ((iff_mem d γ.val).mpr γ.prop)).trans (hpart d r.val.1)

end Colmez.RankChain
