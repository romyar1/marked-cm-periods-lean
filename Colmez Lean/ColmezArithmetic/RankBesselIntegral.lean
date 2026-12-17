import ColmezArithmetic.RankBesselClasses
import ColmezArithmetic.RankPeriod

/-!
# The Bessel integral is the weak half of the class expansion

Oddness of the string makes the unipotent character multiplicative
on the unipotent factors of the Bessel group. The proof of that step
adapts Axiom Math, `Lib/Weil/Periods/Equivariant.lean`, lines 366–383,
revision c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.

A level decomposition and a rational cutoff suffice for all source
forms and tests simultaneously, with one common finite volume.
-/

noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Measure
open scoped Classical

namespace Colmez.RankChain
variable {E ι X C : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (hs : Odd s) (J : Subgroup (Gf E ι)) (K : Subgroup (Gf E X))

/-- The finite level pulls back to an element in the source level
and a unipotent with trivial character. -/
def BesselLevel : Prop :=
  ∀ k : Y.besselFin, k.val ∈ J → ∃ u ∈ Y.unipotent, ∃ a ∈ K,
    Y.unipotentChar u = 1 ∧ ((1, k.val) : G E ε) = u * Y.inclX (1, a)

include hs in
theorem character_factor (p r : Y.besselGroup) :
    Y.unipotentChar (↑(p * r) * (Y.inclX (Y.leviPart (p * r)))⁻¹) =
      Y.unipotentChar (p * (Y.inclX (Y.leviPart p))⁻¹) *
        Y.unipotentChar (r * (Y.inclX (Y.leviPart r))⁻¹) := by
  have hd (x : Y.besselGroup) : HasDegreeGe Y.gradeOf Y.gradeOf 2
      (V.ratCoordMatrix (x * (Y.inclX (Y.leviPart x))⁻¹) - 1) :=
    Y.hasDegreeGe_two_of_odd hs (Y.mul_inv_inclX_leviPart_mem x)
  have he : (↑(p * r) : G E ε) * (Y.inclX (Y.leviPart (p * r)))⁻¹ =
      ((p : G E ε) * (Y.inclX (Y.leviPart p))⁻¹) *
        (Y.inclX (Y.leviPart p) * ((r : G E ε) * (Y.inclX (Y.leviPart r))⁻¹) *
          (Y.inclX (Y.leviPart p))⁻¹) := by
    rw [map_mul, map_mul, Subgroup.coe_mul]
    group
  rw [he, Y.unipotentChar_mul (hd p) (Y.hasDegreeGe_conj (Y.inclX_mem_besselGroup _)
    (hd r)), Y.unipotentChar_conj]

variable {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (hlev : BesselLevel Y J K)
include hs hlev

theorem source_level (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : levelSpace (algFormRep κ e) K)
    (p : Y.besselGroup) (k : Y.besselFin) (hk : k.val ∈ J) :
    Y.sourceFn t φ.val (p * Y.besselProdEquiv (1, k)) = Y.sourceFn t φ.val p := by
  obtain ⟨u, hu, a, ha, hχ, h⟩ := hlev k hk
  let r := Y.besselProdEquiv (1, k)
  have hr : r.val = u * Y.inclX (1,a) := h
  have hlevi : Y.leviPart r = (1,a) := by
    have hh : r = ⟨u * Y.inclX (1,a),
        mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup _)⟩ := Subtype.ext hr
    rw [hh, Y.leviPart_mul_inclX hu]
  have hone : Y.unipotentChar (r.val * (Y.inclX (Y.leviPart r))⁻¹) = 1 := by
    rw [hlevi, hr, mul_inv_cancel_right, hχ]
  have hf : algFormRep κ e a φ.val = φ.val := by
    simpa only [MonoidHom.one_apply, one_smul] using mem_levelSpace.mp φ.prop ⟨a, ha⟩
  have hpoint : φ.val.val ((Y.leviPart p).2 * a) = φ.val.val (Y.leviPart p).2 :=
    congrFun (congrArg Subtype.val hf) _
  change Y.sourceFn t φ.val (p * r) = _
  rw [sourceFn, character_factor Y hs, hone, mul_one, map_mul, hlevi, sourceFn,
    algFormCoeff_apply, algFormCoeff_apply, Prod.fst_mul, mul_one, Prod.snd_mul, hpoint]

variable [IsLevel J] [Fintype C] (u : C → Y.besselFin) (β : C → GInf E ε → ENNReal)

set_option maxHeartbeats 900000 in
theorem weak_sum (hβ : ∀ c, Measurable (β c))
    (hcut : IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c, classWeight Y J u β c r) :
    ∃ v : ℝ, 0 < v ∧ ∀ (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (g : GInf E ε)
      (φ : levelSpace (algFormRep κ e) K) (a : GInf E ε → ℂ) (y : levelSpace (V.formRep a) J),
      (∫ r : Y.besselGroup, Y.sourceFn t φ.val r * star (y.val (r.val * (g,1))) ∂Y.besselMeasure) =
      (v : ℂ) * ∑ c, ∫ s : Y.besselReal, (β c s.val).toReal •
        (Y.sourceFn t φ.val (Y.besselProdEquiv (s,u c)) * star (y.val (s.val * g, (u c).val))) ∂haar := by
  obtain ⟨v,hv,hclass⟩ := bessel_classes Y J u β hβ hcut
  refine ⟨v,hv,fun t g φ a y ↦ ?_⟩
  let f (r : Y.besselGroup) := Y.sourceFn t φ.val r * star (y.val (r.val * (g,1)))
  have hW := Y.isEquivariant_sourceFn hs t φ.val
  have hy := y.val.2.toIsAutomorphic
  have hf : Measurable f :=
    (hW.continuous.mul (hy.conj.continuous.comp (by fun_prop))).measurable
  have hrat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft f := by
    intro γ hγ r
    have hγ' : γ.val ∈ V.Γ := (Subgroup.mem_subgroupOf.mp hγ).1
    simp only [f, hW.rat_mul γ hγ', Subgroup.coe_mul, mul_assoc, hy.rat_mul γ hγ']
  have hk (r : Y.besselGroup) (k : Y.besselFin) (hk : k.val ∈ J) :
      f (r * Y.besselProdEquiv (1,k)) = f r := by
    have hcomm : (Y.besselProdEquiv (1,k)).val * (g,1) = (g,1) * (1,k.val) := by
      change ((1,k.val) : G E ε) * (g,1) = _
      simp
    unfold f
    rw [source_level Y hs J K hlev t φ _ _ hk, Subgroup.coe_mul, mul_assoc, hcomm,
      ← mul_assoc, mem_levelSpace_formRep_iff.mp y.prop _ hk]
  have hint : Integrable f Y.besselMeasure :=
    bessel_integrable Y (g,1) (W := Y.sourceFn t φ.val) (y := star y.val.val) hW hy.conj
  refine (hclass hf hrat hk hint).trans ?_
  simp [f, Grading.besselProdEquiv]

end Colmez.RankChain
