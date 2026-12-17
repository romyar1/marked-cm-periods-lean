import ColmezArithmetic.GoodWildPolynomial
import ColmezArithmetic.GoodWildDetect

/-!
# The last companion row from the uniformizer spectrum
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed
open Tate.LeadingCoefficient

variable {p h : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I : Type} [Fintype I]
    {v : I → ℂ_[p]} {D : Coord h d → MvPowerSeries I ℂ_[p]}
    {P : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]}

def companion (s : Fin h) (α : Fin (d s) → ℂ_[p]) :
    MvPowerSeries (Coord h d) ℂ_[p] :=
  ∑ j : Fin (d s), C (-(∏ k, (Polynomial.X - Polynomial.C (α k))).coeff j.val) * X (⟨s,j⟩ : Coord h d)

theorem companion_coeff (s : Fin h) (α : Fin (d s) → ℂ_[p]) (y : Fin (d s)) :
    coeff (Finsupp.single (⟨s,y⟩ : Coord h d) 1) (companion (d := d) s α) =
      -(∏ k, (Polynomial.X - Polynomial.C (α k))).coeff y.val := by
  classical
  rw [companion,map_sum,Finset.sum_eq_single y]
  · rw [coeff_C_mul,coeff_X,ite_eq_left rfl,mul_one]
  · intro k _ hne
    rw [coeff_C_mul,coeff_X,ite_eq_right,mul_zero]
    intro he
    have h := Finsupp.single_left_injective one_ne_zero he
    exact hne (by simpa using h.symm)
  · simp

/-- A row may have repeated eigenvalues. It suffices that its
degree-d polynomial vanishes on every eigenvalue visible in the
first tangent of the row. -/
def Spectrum (D : Coord h d → MvPowerSeries I ℂ_[p]) (v : I → ℂ_[p])
    (s : Fin h) (hs : 0 < d s) (α : Fin (d s) → ℂ_[p]) : Prop :=
  ∀ i, coeff (Finsupp.single i 1) (D ⟨s,⟨0,hs⟩⟩) ≠ 0 → ∃ j, α j = v i

theorem IteratedRows.last (H : IteratedRows D v) (hs : SplitCoordinates D)
    (hp : ∀ x, (P x).subst D = rescale v (D x))
    (s : Fin h) (n : Fin (d s)) (hn : n.val + 1 = d s)
    (α : Fin (d s) → ℂ_[p]) (hα : Spectrum D v s (Fin.pos n) α) (y : Fin (d s)) :
    coeff (Finsupp.single (⟨s,y⟩ : Coord h d) 1) (P ⟨s,n⟩) =
      -(∏ k, (Polynomial.X - Polynomial.C (α k))).coeff y.val := by
  rw [← companion_coeff (d := d) s α y]
  apply hs.detect
  intro i
  have hD := hasSubst_of_constantCoeff_zero hs.origin
  rw [hp,coeff_rescale,Finsupp.prod_single_index (h := fun j k => v j ^ k)
    (pow_zero _),pow_one,H.first s (Fin.pos n),← mul_assoc,← pow_succ',hn]
  conv_rhs =>
    unfold companion
    rw [← substAlgHom_apply hD,map_sum]
  simp only [substAlgHom_apply,subst_mul hD,subst_C,subst_X hD,map_sum,coeff_C_mul]
  let Q := ∏ k, (Polynomial.X - Polynomial.C (α k))
  let b := coeff (Finsupp.single i 1) (D ⟨s,⟨0,Fin.pos n⟩⟩)
  calc
    _ = (∑ j : Fin (d s), -Q.coeff j.val * v i ^ j.val) * b := by
      by_cases hz : b = 0
      · change v i ^ d s * b = _
        rw [hz,mul_zero,mul_zero]
      rw [show (∑ j : Fin (d s), -Q.coeff j.val * v i ^ j.val) = v i ^ d s from
        companion_eval α (hα i hz)]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [H.first s (Fin.pos n) j i,mul_assoc]

end Colmez.Local.Good
