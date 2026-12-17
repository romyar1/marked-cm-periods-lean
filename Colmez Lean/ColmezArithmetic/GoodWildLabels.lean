import ColmezArithmetic.GoodWildLast
import ColmezArithmetic.GoodWildEquivariance

/-!
# The uniformizer spectrum from the labelled Lie axes
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries
open Tate.LeadingCoefficient

variable {p h : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I : Type} {D : Coord h d → MvPowerSeries I ℂ_[p]}
    {u v : I → ℂ_[p]} {ζ : ℂ_[p]} {r : ℝ}

/-- Group the Lie axes belonging to this factor into residue rows.
The other factors may be present in the same Lie chart. -/
theorem spectrum_of_labels (S : Fin h → Finset I) (hS : ∀ t : Fin h, (S t).card = d t)
    (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hU : ∀ x, rescale u (D x) = C (rowAction d ζ x) * D x)
    (hIn : ∀ x i, coeff (Finsupp.single i 1) (D x) ≠ 0 → ∃ t, i ∈ S t)
    (hu : ∀ t : Fin h, ∀ i ∈ S t, u i = ζ ^ (p ^ t.val))
    (hv : ∀ t : Fin h, ∀ i ∈ S t, ‖v i‖ = r)
    (t : Fin h) (ht : 0 < d t) :
    ∃ α : Fin (d t) → ℂ_[p], (∀ j, ‖α j‖ = r) ∧ Spectrum D v t ht α := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card (↥(S t)) = d t by
    rw [Fintype.card_coe,hS])
  refine ⟨fun j => v (e.symm j),fun j => hv t _ (e.symm j).property,?_⟩
  intro i hi
  obtain ⟨s,his⟩ := hIn _ _ hi
  have hst : t = s := by
    by_contra hne
    exact hi (row_tangent hζ hU (hu s i his) _ hne)
  subst s
  exact ⟨e ⟨i,his⟩,by simp⟩

end Colmez.Local.Good
