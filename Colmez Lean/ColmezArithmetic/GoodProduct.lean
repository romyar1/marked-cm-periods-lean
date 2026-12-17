import ColmezArithmetic.GoodWeight
import Colmez.MatrixCongruence

/-!
# Finite factorization by linear gradings

If the weight-zero directions cover the required degrees and the
other directions have strict sign for each grading, then the product
of the corresponding projections recovers the series through that degree.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset MatrixCongruence

variable {σ A K : Type} [DecidableEq σ] [Field K] {F : MvPowerSeries σ K}
    {w v : (σ →₀ ℕ) →+ ℤ}

def StrictSign (w v : (σ →₀ ℕ) →+ ℤ) : Prop :=
  (∀ d, d ≠ 0 → v d = 0 → 0 < w d) ∨ (∀ d, d ≠ 0 → v d = 0 → w d < 0)

theorem StrictSign.kill (h : StrictSign w v) (hf : F.constantCoeff = 1) :
    balanced w (balanced v F) = 1 := by
  rcases h with h | h
  · refine balanced_positive (by simp [hf]) fun d hd hw => ?_
    exact balanced_support v hf (fun hv => (h d hd hv).not_ge hw)
  · refine balanced_negative (by simp [hf]) fun d hd hw => ?_
    rw [AddMonoidHom.neg_apply,neg_nonpos] at hw
    exact balanced_support v hf (fun hv => (h d hd hv).not_ge hw)

theorem balanced_prod (S : Finset A) (f : A → MvPowerSeries σ K)
    (hf : ∀ i, (f i).constantCoeff = 1) :
    balanced w (∏ i ∈ S, f i) = ∏ i ∈ S, balanced w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    apply balanced_neutral (by simp)
    intro d hd
    have hn : d ≠ 0 := fun h => by subst d; simp at hd
    simp [coeff_one,hn]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,balanced_mul _ (hf i) (by simp [hf]),ih]

variable (S : Finset A) (W : A → (σ →₀ ℕ) →+ ℤ)
    (hs : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → StrictSign (W i) (W j))

include hs in
theorem recover_projection (hf : F.constantCoeff = 1) (i : A) (hi : i ∈ S) :
    balanced (W i) (∏ j ∈ S, balanced (W j) F) = balanced (W i) F := by
  rw [balanced_prod _ _ (fun _ => by simp [hf]),prod_eq_single_of_mem i hi]
  · exact balanced_neutral (by simp [hf]) (fun _ hd => balanced_support _ hf hd)
  · exact fun j hj hji => (hs i hi j hj hji).kill hf

include hs in
theorem factorization [Finite σ] (H : ℕ) (hf : F.constantCoeff = 1)
    (cover : ∀ d : σ →₀ ℕ, d ≠ 0 → d.degree ≤ H → ∃ i ∈ S, W i d = 0) :
    jet H F = jet H (∏ i ∈ S, balanced (W i) F) := by
  let P := ∏ i ∈ S, balanced (W i) F
  let R := F * P⁻¹
  have hp : P.constantCoeff = 1 := by simp [P,hf]
  have hr : R.constantCoeff = 1 := by simp [R,hf,hp]
  have he : R * P = F := by
    rw [show R = F * P⁻¹ from rfl, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp [hp]),mul_one]
  have ho (i : A) (hi : i ∈ S) : balanced (W i) R = 1 := by
    have hu : IsUnit (balanced (W i) P) := isUnit_iff_constantCoeff.mpr (by simp [hp])
    apply hu.mul_right_cancel
    rw [← balanced_mul _ hr hp,one_mul,he]
    exact (recover_projection S W hs hf i hi).symm
  have hzero (d : σ →₀ ℕ) : d ≠ 0 → d.degree ≤ H → coeff d R = 0 := by
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro hd hdeg
      obtain ⟨i,hi,hw⟩ := cover d hd hdeg
      have hl : ∀ a < d, a ≠ 0 → coeff a R = 0 :=
        fun a ha hn => ih a ha hn ((Finsupp.degree_mono ha.le).trans hdeg)
      rw [← balanced_leading hd hw hr hl,ho i hi,coeff_one,ite_eq_right hd]
  have hj : jet H R = 1 := by
    rw [← map_one (jet H),jet_eq_iff]
    intro d hd
    by_cases hn : d = 0
    · subst d; simp [hr]
    rw [hzero d hn hd,coeff_one,ite_eq_right hn]
  change jet H F = jet H P
  rw [← he,map_mul,hj,one_mul]

end Colmez.Local.Fixed
