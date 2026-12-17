import ColmezArithmetic.GoodWildTangent

/-!
# Lifting diagonal actions to a local formal factor
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary

variable {p : ℕ} [Fact p.Prime] {I T : Type} [Fintype I] [Fintype T]
    {A : T → MvPowerSeries I ℂ_[p]} {P G : T → MvPowerSeries T ℂ_[p]}
    {u v : I → ℂ_[p]}

/-- The local factor is part of a formal coordinate chart over the
fraction field. No assertion of integrality is made for its section. -/
structure SplitCoordinates (A : T → MvPowerSeries I ℂ_[p]) : Prop where
  origin : ∀ x, (A x).constantCoeff = 0
  section_exists : ∃ B : I → MvPowerSeries T ℂ_[p], (∀ j, (B j).constantCoeff = 0) ∧
    ∀ x, (A x).subst B = X x

namespace SplitCoordinates

theorem injective (H : SplitCoordinates A) : Function.Injective
    (subst A : MvPowerSeries T ℂ_[p] → MvPowerSeries I ℂ_[p]) := by
  obtain ⟨B,hb,he⟩ := H.section_exists
  intro F G h
  have h' := congrArg (subst B) h
  simpa only [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero H.origin)
    (hasSubst_of_constantCoeff_zero hb),he,subst_self,id_eq] using h'

omit [Fintype I] in
theorem centered (H : SplitCoordinates A) (he : ∀ x, (G x).subst A = rescale v (A x)) (x : T) :
    (G x).constantCoeff = 0 := by
  rw [← origin_subst A H.origin,he]
  simp [H.origin]

theorem commute (H : SplitCoordinates A) (hP : ∀ x, (P x).subst A = rescale u (A x))
    (hG : ∀ x, (G x).subst A = rescale v (A x)) (x : T) :
    (G x).subst P = (P x).subst G := by
  apply H.injective
  have ha := hasSubst_of_constantCoeff_zero H.origin
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (H.centered hP)) ha,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (H.centered hG)) ha]
  simp only [hP,hG,← rescale_subst H.origin,rescale_rescale,mul_comm u v]

theorem scalar_tangent (H : SplitCoordinates A) {c : ℂ_[p]}
    (hG : ∀ x, (G x).subst A = rescale (fun _ => c) (A x)) [DecidableEq T] (x y : T) :
    coeff (Finsupp.single y 1) (G x) = if y = x then c else 0 := by
  obtain ⟨B,hb,he⟩ := H.section_exists
  have hs := hasSubst_of_constantCoeff_zero hb
  have hh : (rescale (fun _ => c) (A x)).subst B = G x := by
    rw [← hG,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero H.origin) hs]
    simp only [he,subst_self,id_eq]
  have hw : coeff (Finsupp.single y 1) ((rescale (fun _ => c) (A x)).subst B) =
      c * coeff (Finsupp.single y 1) ((A x).subst B) := by
    rw [← coeff_first,← coeff_first,New.pderiv_subst hs,New.pderiv_subst hs,
      map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,map_mul,origin_subst B hb,origin_subst B hb,coeff_first,coeff_first,
      coeff_rescale,Finsupp.prod_single_index (h := fun (_ : I) n => c ^ n) (pow_zero _),
      pow_one,mul_assoc,coeff_first]
  rw [hh,he,coeff_X] at hw
  simpa [Finsupp.single_eq_single_iff,mul_ite] using hw

end SplitCoordinates

end Colmez.Local.Good
