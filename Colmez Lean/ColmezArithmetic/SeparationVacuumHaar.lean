import Lib.Weil.Construction.ThetaDictionary

/-!
# The primitive coefficient and the Haar norm on the period torus

The two quotients below carry probability Haar measure. The argument
adapts Axiom Math, revision c578e9b1,
`New/Derivatives/Vacuum/CubicalConjugateHeight.lean`, lines 186–322.
It uses only the actual analytic section on the real period lattice.
-/

noncomputable section
open New New.Space NumberField
open scoped Classical
namespace Colmez.Vacuum
variable (E : Type) [Field E] [CMType E] [WeilData E]

def sectionFn (c : ℂ) := entireTheta (c • (stdSpace E Unit).vacElem)

def torusNormSq (F : (InfinitePlace E × Unit → ℂ) → ℂ) : ℝ :=
  (quotMean (realLattice E Unit).toAddSubgroup (fun z =>
    ((‖F z * Fock.realVac z‖ ^ 2 : ℝ) : ℂ))).re

private def adelicNormSq (c : ℂ) : ℝ :=
  let V := stdSpace E Unit
  let f := c • V.vacElem
  (quotMean V.ratVectors (fun x : Unit → 𝔸 E => f x * (starRingEnd ℂ) (f x))).re

private theorem adelicNormSq_eq (c : ℂ) : adelicNormSq E c = ‖c‖ ^ 2 := by
  let V := stdSpace E Unit
  change (quotMean V.ratVectors fun x : Unit → 𝔸 E ↦
    (c • V.vacElem) x * (starRingEnd ℂ) ((c • V.vacElem) x)).re = ‖c‖ ^ 2
  rw [← V.dataInner_eq_quotMean]
  simp [map_smulₛₗ, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, -Complex.ofReal_pow]

open MeasureTheory in
open scoped New.IsDualFamily in
private theorem quotientMean_of_surjective_mod_periods
    {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (Λ : AddSubgroup A) (Γ : AddSubgroup B) [CompactSpace (A ⧸ Λ)] [CompactSpace (B ⧸ Γ)]
    (φ : A →+ B) (hφ : Continuous φ) (hmap : Λ ≤ Γ.comap φ)
    (hs : ∀ b : B, ∃ a : A, b - φ a ∈ Γ) {F : B → ℂ} (hF : IsContPeriodic Γ F) :
    quotMean Λ (fun a ↦ F (φ a)) = quotMean Γ F := by
  let ψ := QuotientAddGroup.map Λ Γ φ hmap
  have hψ : Continuous ψ := (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    (QuotientAddGroup.continuous_mk.comp hφ)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨a, ha⟩ := hs b
    exact ⟨QuotientAddGroup.mk a, (QuotientAddGroup.eq_iff_sub_mem.mpr ha).symm⟩
  have hp : MeasurePreserving ψ (.addHaarMeasure ⊤) (.addHaarMeasure ⊤) :=
    ψ.measurePreserving hψ hsurj (by simp)
  have hread (q : A ⧸ Λ) : F (φ q.out) = F (ψ q).out := by
    rw [← hF.apply_out_mk (φ q.out)]
    congr 2
    change ψ (QuotientAddGroup.mk q.out) = ψ q
    rw [QuotientAddGroup.out_eq']
  change (∫ q : A ⧸ Λ, F (φ q.out) ∂.addHaarMeasure ⊤) = _
  simp_rw [hread]
  unfold quotMean
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hF.continuous_out.aestronglyMeasurable]

private theorem vacuum_norm_finite_period {E : Type} [Field E] [CMType E] [WeilData E]
    (V : Space E Unit 1) (u : Unit → 𝔸f E) (hu : u ∈ stdLattice E Unit) (x : Unit → 𝔸 E) :
    ‖V.vacElem (x + finVec u)‖ = ‖V.vacElem x‖ := by
  have h := congrArg (fun f : 𝒮 V ↦ ‖f x‖) (V.finHeisenbergOp_vacElem hu)
  simpa [Space.finHeisenbergOp, Space.rho_apply, Space.smul_apply, norm_mul,
    (stdLattice.isOfFinOrder_semichar u).norm_eq_one, Heisenberg.norm_eq_one] using h


theorem torusNormSq_section (c : ℂ) : torusNormSq E (sectionFn E c) = ‖c‖ ^ 2 := by
  rw [← adelicNormSq_eq E c]
  symm
  let V := stdSpace E Unit
  let F (x : Unit → 𝔸 E) : ℂ := (‖(c • V.vacElem) x‖ ^ 2 : ℝ)
  let Γ : AddSubgroup (Unit → 𝔸 E) := {
    carrier := {r | ∀ x, ‖V.vacElem (x + r)‖ = ‖V.vacElem x‖}
    zero_mem' := by simp
    add_mem' := fun ha hb x ↦ by rw [← add_assoc, hb, ha]
    neg_mem' := fun {r} hr x ↦ by simpa using (hr (x + -r)).symm }
  have hF : IsContPeriodic Γ F := by
    refine ⟨by fun_prop (disch := assumption), fun r hr x ↦ ?_⟩
    change ∀ x, ‖V.vacElem (x + r)‖ = ‖V.vacElem x‖ at hr
    simp only [F, Space.smul_apply, norm_mul, add_comm r, hr]
  have hrat (γ : Unit → E) : V.vecAtPoint γ ∈ Γ := by
    intro x
    simpa only [add_comm x, norm_mul, Heisenberg.norm_eq_one, one_mul] using
      congrArg (‖·‖) (V.apply_vecAtPoint_add V.vacElem γ x)
  have hfin (u : Unit → 𝔸f E) (hu : u ∈ stdLattice E Unit) : finVec u ∈ Γ :=
    vacuum_norm_finite_period V u hu
  have hle : V.ratVectors ≤ Γ := by rintro _ ⟨γ, rfl⟩; exact hrat γ
  let qmap := QuotientAddGroup.map V.ratVectors Γ (AddMonoidHom.id _) hle
  have hqmap : Continuous qmap := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    QuotientAddGroup.continuous_mk
  have hsurj : Function.Surjective qmap := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let : CompactSpace ((Unit → 𝔸 E) ⧸ Γ) :=
    ⟨hsurj.range_eq ▸ isCompact_range hqmap⟩
  let A := adelicSum E (1 : Unit → ℤˣ)
  have hsplit (z : InfinitePlace E × Unit → ℂ) (y : Unit → 𝔸f E) :
      A.equiv (z, y) = realVec z + finVec y := by
    rw [show (z, y) = (z, 0) + (0, y) by simp, map_add, adelicSum_real_eq_realVec]
    congr 1
    change (adelicSum E (1 : Unit → ℤˣ)).equiv (0, y) = finVec y
    aesop (add simp adelicSum)
  have hγ (γ : Unit → E) : realVec (realImage γ) + finVec (finiteImage γ) ∈ Γ := by
    rw [← hsplit, ← vecAtPoint_eq_adelicSum γ V]
    exact hrat γ
  have hmap : (realLattice E Unit).toAddSubgroup ≤ Γ.comap realVec := by
    intro z hz
    obtain ⟨γ, h, rfl⟩ := mem_realLattice.mp hz
    exact (Γ.add_mem_cancel_right (hfin _ (mem_idealLattice.mp h))).mp (hγ γ)
  have hs (x : Unit → 𝔸 E) : ∃ z, x - realVec z ∈ Γ := by
    obtain ⟨⟨z, y⟩, rfl⟩ := A.equiv.surjective x
    obtain ⟨γ, h, -⟩ := exists_finiteImage_approx V.vacElem_mem_finitePart y
    refine ⟨z - realImage γ, ?_⟩
    rw [hsplit, map_sub]
    have hdiff : finVec (finiteImage γ - y) = finVec (finiteImage γ) - finVec y := by
      ext i <;> simp [finVec, mul_sub]
    have h := Γ.sub_mem (hγ γ) (hfin _ h)
    rw [hdiff] at h
    convert h using 1
    abel
  have hmean := quotientMean_of_surjective_mod_periods (realLattice E Unit).toAddSubgroup Γ
    realVec continuous_realVec hmap hs hF
  have hr := quotMean_comp V.ratVectors (AddMonoidHom.id _) hF hle Function.surjective_id continuous_id

  have hz (z : InfinitePlace E × Unit → ℂ) :
      (c • V.vacElem) (realVec z) = sectionFn E c z * Fock.realVac z := by
    exact (div_eq_iff (by simp [Fock.realVac])).mp (show
      (c • V.vacElem) (realVec z) / Fock.realVac z = sectionFn E c z from rfl)
  have hadd : adelicNormSq E c = (quotMean V.ratVectors F).re := by
    apply congrArg Complex.re
    apply congrArg (quotMean V.ratVectors)
    funext x
    exact (Complex.mul_conj _).trans (congrArg (fun r : ℝ ↦ (r : ℂ)) (Complex.normSq_eq_norm_sq _))
  rw [hadd, show quotMean V.ratVectors F = quotMean Γ F from hr, ← hmean]
  simp only [torusNormSq, F, hz]


theorem log_torus_norm (c : ℂ) :
    Real.log (Real.sqrt (torusNormSq E (sectionFn E c))) = Real.log ‖c‖ := by
  rw [torusNormSq_section, Real.sqrt_sq (norm_nonneg _)]

end Colmez.Vacuum
