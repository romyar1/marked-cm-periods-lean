import Lib.Adelic.QuotientMeasure.MovingTheQuotient
import Lib.Weil.Periods.RealAndFinitePoints

/-!
# Computing the weak Bessel quotient integral on finite classes

Adapted from Axiom Math, `New/Spanning/Unfolding/SeriesPeriod.lean`,
lines 490–503 and 557–611 at revision c578e9b1, under Apache 2.0.
See `third_party/erh-totally-real`. The class set and grading are
arbitrary here. The arithmetic decomposition enters only through
a partition of unity on the rational orbits.
-/

noncomputable section
open New New.Space New.Grading MeasureTheory Measure
open scoped Classical

namespace Colmez.RankChain

variable {E ι X C : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (J : Subgroup (Gf E ι)) (u : C → Y.besselFin)
    (β : C → GInf E ε → ENNReal)

def classWeight (c : C) (r : Y.besselGroup) : ENNReal :=
  if (u c).val⁻¹ * r.val.2 ∈ J then β c r.val.1 else 0

variable [IsLevel J] [Fintype C]

set_option maxHeartbeats 900000 in
theorem bessel_classes (hβ : ∀ c, Measurable (β c))
    (hcut : IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c, classWeight Y J u β c r) :
    ∃ v : ℝ, 0 < v ∧ ∀ {f : Y.besselGroup → ℂ}, Measurable f →
      (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft f →
      (∀ (r : Y.besselGroup) (k : Y.besselFin), k.val ∈ J →
        f (r * Y.besselProdEquiv (1, k)) = f r) →
      Integrable f Y.besselMeasure →
      (∫ r : Y.besselGroup, f r ∂Y.besselMeasure) = (v : ℂ) * ∑ c,
        ∫ s : Y.besselReal, (β c s.val).toReal • f (Y.besselProdEquiv (s, u c)) ∂haar := by
  obtain ⟨v,hv,hcoset⟩ := Y.exists_integral_eq_mul_integral_besselReal J
  refine ⟨v, hv, fun {f} hf hrat hlevel hint ↦ ?_⟩
  let Φ (c : C) (s : Y.besselReal) : ℂ :=
    (β c s.val).toReal • f (Y.besselProdEquiv (s, u c))
  have hmeas (c : C) : Measurable (classWeight Y J u β c) :=
    Measurable.indicator ((hβ c).comp (measurable_fst.comp measurable_subtype_coe))
      ((IsLevel.isOpen (K := J)).preimage_of_continuous.measurableSet)
  have hinv (γ : Y.ratBessel.subgroupOf Y.besselGroup) (r : Y.besselGroup) :
      f (γ • r) = f r := hrat γ γ.2 r
  have hfin : ∀ᵐ r : Y.besselGroup ∂haar, ∑ c, classWeight Y J u β c r < ⊤ :=
    hcut.ae_cutoff_lt_top
  have hInt (c : C) : Integrable (fun r ↦ (classWeight Y J u β c r).toReal • f r) haar := by
    have hsum : Integrable (fun r ↦ (∑ c, classWeight Y J u β c r).toReal • f r) haar :=
      (hcut.integrable_orbitMeasure_iff hinv hf).mp hint
    refine hsum.mono (((hmeas c).ennreal_toReal.smul hf).aestronglyMeasurable)
      (hfin.mono fun r hr ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    gcongr
    exacts [hr.ne, Finset.single_le_sum (f := fun c ↦ classWeight Y J u β c r) (by simp) (by simp)]
  have hprod (c : C) (s : Y.besselReal) (k : Y.besselFin) :
      (classWeight Y J u β c (Y.besselProdEquiv (s, u c) * Y.besselProdEquiv (1, k))).toReal •
          f (Y.besselProdEquiv (s, u c) * Y.besselProdEquiv (1, k)) =
        Φ c s * (J : Set (Gf E ι)).indicator 1 k.val := by
    by_cases hk : k.val ∈ J
    · rw [hlevel _ k hk]
      simp [Φ, classWeight, Grading.besselProdEquiv, hk]
    · simp [classWeight, Grading.besselProdEquiv, hk]
  have hclass (c : C) : (∫ r, (classWeight Y J u β c r).toReal • f r ∂haar) =
      (v : ℂ) * ∫ s, Φ c s ∂haar :=
    (hcoset (u c) (fun s k ↦ by
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one] using hprod c s k) (hInt c)).2
  calc
    _ = ∫ r, (∑ c, classWeight Y J u β c r).toReal • f r ∂haar := hcut.integral_orbitMeasure hinv
    _ = ∫ r, ∑ c, (classWeight Y J u β c r).toReal • f r ∂haar := by
      refine integral_congr_ae (hfin.mono fun r hr ↦ ?_)
      simp only [ENNReal.toReal_sum fun c hc ↦ (ENNReal.sum_lt_top.mp hr c hc).ne, Finset.sum_smul]
    _ = ∑ c, ∫ r, (classWeight Y J u β c r).toReal • f r ∂haar :=
      integral_finsetSum _ fun c _ ↦ hInt c
    _ = _ := by simp only [hclass, Finset.mul_sum, Φ]

end Colmez.RankChain
