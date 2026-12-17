import ColmezArithmetic.LocalFamily

/-!
# Ordinary derivative rings in smooth parameters

The formal exponential need not have integral coefficients. Its
coordinate derivatives must be integral functions in the smooth
parameters. The chain rule then proves stability of their entire
pullback ring under the Lie derivatives.
-/

noncomputable section
namespace Colmez.Local

open New MvPowerSeries

variable {σ τ : Type} {p : ℕ} [Fact p.Prime]

namespace DifferentialRing

/-- Adjoin a family of generators whose derivatives are polynomial
expressions in the generators over the old ring. -/
theorem adjoin (R : DifferentialRing σ p) (S : Set (MvPowerSeries σ ℂ_[p]))
    (h0 : ∀ F ∈ S, ‖F.constantCoeff‖ ≤ 1)
    (hd : ∀ F ∈ S, ∀ i, pderiv i F ∈ Subring.closure ((R.ring : Set _) ∪ S)) :
    ∃ D : DifferentialRing σ p, R.ring ≤ D.ring ∧ S ⊆ D.ring := by
  let T := Subring.closure ((R.ring : Set _) ∪ S)
  have hin : R.ring ≤ T := fun _ h => Subring.subset_closure (Or.inl h)
  have ho : T ≤ (valRingCp p).comap constantCoeff := by
    apply Subring.closure_le.mpr
    rintro F (h | h)
    · exact R.origin F h
    · exact h0 F h
  refine ⟨⟨T, fun F h => ho h, ?_⟩, hin, fun _ h => Subring.subset_closure (Or.inr h)⟩
  intro F hF i
  induction hF using Subring.closure_induction with
  | mem F h =>
    rcases h with h | h
    · exact hin (R.derivative F h i)
    · exact hd F h i
  | zero => simp
  | one => simp
  | add _ _ _ _ h g => simpa using T.add_mem h g
  | neg _ _ h => simpa using T.neg_mem h
  | mul _ _ hF hG h g =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem hF g) (T.mul_mem hG h)

end DifferentialRing

namespace SmoothChart

variable [Fintype τ] (u : τ → MvPowerSeries σ ℂ_[p])

def functions (hu : ∀ i, (u i).constantCoeff = 0) : Subring (MvPowerSeries σ ℂ_[p]) :=
  ((substAlgHom (R := ℂ_[p]) (hasSubst_of_constantCoeff_zero hu)).toRingHom.comp
    seriesToCp).range

theorem mem_iff (hu : ∀ i, (u i).constantCoeff = 0) {F : MvPowerSeries σ ℂ_[p]} :
    F ∈ functions u hu ↔ ∃ f : MvPowerSeries τ (valRingCp p), subst u (seriesToCp f) = F :=
  by rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hu)]; rfl

theorem origin (hu : ∀ i, (u i).constantCoeff = 0) {F : MvPowerSeries σ ℂ_[p]}
    (hF : F ∈ functions u hu) : ‖F.constantCoeff‖ ≤ 1 := by
  obtain ⟨f, rfl⟩ := (mem_iff u hu).mp hF
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero hu),
    finsum_eq_single _ 0]
  · simpa using (show ‖(f.constantCoeff : ℂ_[p])‖ ≤ 1 from f.constantCoeff.property)
  · intro d hd
    obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr hd
    simp [Finsupp.prod, Finset.prod_eq_zero hi, hu, zero_pow (d.mem_support_iff.mp hi)]

theorem derivative (hu : ∀ i, (u i).constantCoeff = 0)
    (hd : ∀ i j, pderiv j (u i) ∈ functions u hu)
    {F : MvPowerSeries σ ℂ_[p]} (hF : F ∈ functions u hu) (j : σ) :
    pderiv j F ∈ functions u hu := by
  obtain ⟨f, rfl⟩ := (mem_iff u hu).mp hF
  rw [pderiv_subst (hasSubst_of_constantCoeff_zero hu)]
  refine (functions u hu).sum_mem fun i _ => (functions u hu).mul_mem ?_ (hd i j)
  exact (mem_iff u hu).mpr ⟨pderiv i f, by rw [seriesToCp, map_pderiv]⟩

theorem constant (hu : ∀ i, (u i).constantCoeff = 0) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) :
    C a ∈ functions u hu := by
  apply (mem_iff u hu).mpr
  exact ⟨C ⟨a, ha⟩, by simp [seriesToCp]⟩

def ring (hu : ∀ i, (u i).constantCoeff = 0)
    (hd : ∀ i j, pderiv j (u i) ∈ functions u hu) : DifferentialRing σ p where
  ring := functions u hu
  origin _ := origin u hu
  derivative _ := derivative u hu hd

end SmoothChart
end Colmez.Local
