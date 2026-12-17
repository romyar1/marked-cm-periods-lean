import ColmezArithmetic.GoodWildRadii
import ColmezArithmetic.GoodWildTangent

/-!
# Cartier integrality of an individual primitive tangent axis
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary
open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi

variable {p h ram : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I T : Type} [DecidableEq I]
    [Fintype T] {Q : Parameters I T p} {i : I} {s : Fin h}

/-- The smooth local factor containing axis i, with its unscaled
coordinates A. The uniformizer is allowed to act with different
eigenvalues on the other Lie axes. The restrictions of the original
smooth functions to axis i factor through this local factor. -/
def WildAxis (Q : Parameters I T p) (i : I) (ram : ℕ) (d : ℕ → ℕ) (s : Fin h) : Prop :=
  ∃ (π₀ : ℂ_[p]) (P G : Coord h d → MvPowerSeries (Coord h d) ℂ_[p])
    (A : Coord h d → MvPowerSeries I ℂ_[p]) (v : I → ℂ_[p]),
    WildLaws h ram d π₀ P G ∧ ‖v i‖ = ‖π₀‖ ∧
    (∀ x, (A x).constantCoeff = 0) ∧ (∀ x, A x ∈ Q.base.ring) ∧
    (∀ x, (P x).subst A = rescale v (A x)) ∧
    (∀ x, (G x).subst A = rescale (fun _ => (p : ℂ_[p])) (A x)) ∧
    (∀ x, x.1 ≠ s → coeff (Finsupp.single i 1) (A x) = 0) ∧
    (∀ j, ∃ F : MvPowerSeries (Coord h d) ℂ_[p], Integral F ∧
      rescale (Pi.single i 1) (Q.u j) = rescale (Pi.single i 1) (F.subst A))

theorem scale_axis {F G : MvPowerSeries I ℂ_[p]}
    (h : rescale (Pi.single i 1) F = rescale (Pi.single i 1) G) (b : ℂ_[p]) :
    rescale (Pi.single i b) F = rescale (Pi.single i b) G := by
  have he : (Pi.single i 1 : I → ℂ_[p]) * Pi.single i b = Pi.single i b := by
    funext k
    by_cases hki : k = i
    · subst k; simp
    simp [Pi.single_eq_of_ne hki]
  simpa only [rescale_rescale,he] using congrArg (rescale (Pi.single i b)) h

theorem WildAxis.integral (H : WildAxis Q i ram d s) {b : ℂ_[p]}
    (hb : ‖b‖ = (p : ℝ) ^ (-((CarryWeight.radius p h (rowCost d ram) s.val : ℚ) : ℝ))) :
    ∀ j, Integral (rescale (Pi.single i b) (Q.u j)) := by
  obtain ⟨π₀,P,G,A,v,hL,hπ,ha,hs,hP,hG,hsupp,hQ⟩ := H
  have ht₀ (k : ℕ) : ∃ t : ℂ_[p], ‖t‖ =
      (p : ℝ) ^ (-((CarryWeight.radius p h (rowCost d ram) k : ℚ) : ℝ)) :=
    exists_scale ⟨p,Fact.out⟩ _
  choose t ht using ht₀
  have hlin (x : Coord h d) (k : I) :
      ‖(Pi.single i b : I → ℂ_[p]) k * coeff (Finsupp.single k 1) (A x)‖ ≤ ‖lam t π₀ x‖ := by
    by_cases hki : k = i
    · subst k
      rw [Pi.single_eq_same]
      by_cases hx : x.1 = s
      · have ht' : ‖t x.1.val‖ = ‖b‖ := by rw [hx,ht,hb]
        rw [norm_mul,lam,norm_mul,norm_pow,ht']
        exact mul_le_mul_of_nonneg_left (hL.tangent_power Q.base ha hs hP i hπ x)
          (norm_nonneg _)
      rw [hsupp x hx,mul_zero,norm_zero]
      exact norm_nonneg _
    rw [Pi.single_eq_of_ne hki,zero_mul,norm_zero]
    exact norm_nonneg _
  have hi := hL.integral (fun k _ _ => ht k) ha hlin hG
  intro j
  obtain ⟨F,hF,he⟩ := hQ j
  rw [scale_axis he b,rescale_subst ha]
  exact integral_subst ⟨fun z => by simp [ha],hi⟩ hF

end Colmez.Local.Good
