import ColmezArithmetic.GoodWild

/-!
# Tangent transport along the companion rows of the uniformizer
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary
open Tate.LeadingCoefficient Tate.ScaledMulPi

variable {p h ram : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I T : Type}
    {π₀ : ℂ_[p]} {P G : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]}

theorem coeff_first (i : I) (F : MvPowerSeries I ℂ_[p]) :
    constantCoeff (pderiv i F) = coeff (Finsupp.single i 1) F := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
  simp

theorem tangent_commutes [Fintype T] {A : T → MvPowerSeries I ℂ_[p]} {v : I → ℂ_[p]}
    {D : T → MvPowerSeries T ℂ_[p]} (ha : ∀ x, (A x).constantCoeff = 0)
    (he : ∀ x, (D x).subst A = rescale v (A x)) (x : T) (i : I) :
    ∑ y, coeff (Finsupp.single y 1) (D x) * coeff (Finsupp.single i 1) (A y) =
      v i * coeff (Finsupp.single i 1) (A x) := by
  have he' := congrArg (fun F => constantCoeff (pderiv i F)) (he x)
  rw [coeff_first i (rescale v _),coeff_rescale,Finsupp.prod_single_index
    (h := fun k n => v k ^ n) (pow_zero _),pow_one,
    New.pderiv_subst (hasSubst_of_constantCoeff_zero ha),map_sum] at he'
  simpa only [map_mul,origin_subst A ha,coeff_first] using he'

theorem tangent_bound (R : DifferentialRing I p) {F : MvPowerSeries I ℂ_[p]}
    (hf : F ∈ R.ring) (i : I) : ‖coeff (Finsupp.single i 1) F‖ ≤ 1 := by
  rw [← coeff_first]
  exact R.origin _ (R.derivative _ hf i)

/-- On a single residue row the tangent of the shifted coordinate is
π times the previous tangent. -/
theorem WildLaws.shift_tangent (H : WildLaws h ram d π₀ P G)
    {A : Coord h d → MvPowerSeries I ℂ_[p]} {v : I → ℂ_[p]}
    (ha : ∀ x, (A x).constantCoeff = 0) (he : ∀ x, (P x).subst A = rescale v (A x))
    (i : I) (s : Fin h) (n : ℕ) (hn : n+1 < d s) :
    coeff (Finsupp.single i 1) (A ⟨s,⟨n+1,hn⟩⟩) =
      v i * coeff (Finsupp.single i 1) (A ⟨s,⟨n,by omega⟩⟩) := by
  let x : Coord h d := ⟨s,⟨n,by omega⟩⟩
  let z : Coord h d := ⟨s,⟨n+1,hn⟩⟩
  rw [← tangent_commutes ha he x i,Finset.sum_eq_single z]
  · rw [H.shift x z hn,ite_eq_left ⟨rfl,rfl⟩,one_mul]
  · rintro ⟨t,k⟩ _ hne
    rw [H.shift x _ hn,ite_eq_right,zero_mul]
    rintro ⟨ht,hk⟩
    have ht' : t = s := Fin.ext ht
    subst t
    exact hne (by unfold z; congr 1; exact Fin.ext hk)
  · simp

theorem WildLaws.tangent_power (H : WildLaws h ram d π₀ P G)
    (R : DifferentialRing I p) {A : Coord h d → MvPowerSeries I ℂ_[p]} {v : I → ℂ_[p]}
    (ha : ∀ x, (A x).constantCoeff = 0) (hs : ∀ x, A x ∈ R.ring)
    (he : ∀ x, (P x).subst A = rescale v (A x))
    (i : I) (hi : ‖v i‖ = ‖π₀‖) (x : Coord h d) :
    ‖coeff (Finsupp.single i 1) (A x)‖ ≤ ‖π₀‖ ^ (x.2 : ℕ) := by
  obtain ⟨s,n,hn⟩ := x
  change ‖coeff (Finsupp.single i 1) (A ⟨s,⟨n,hn⟩⟩)‖ ≤ ‖π₀‖ ^ n
  induction n with
  | zero =>
    rw [pow_zero]
    exact tangent_bound R (hs _) i
  | succ n ih =>
    rw [H.shift_tangent ha he i s n hn,norm_mul,hi,pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (norm_nonneg _)

end Colmez.Local.Good
