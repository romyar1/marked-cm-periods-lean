import ColmezArithmetic.GoodWildPresent

/-!
# Teichmüller units and multiplication by p in an unramified factor
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary
open Tate.LeadingCoefficient

variable {p h : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {I T : Type} [Fintype I] [DecidableEq I]
    [Fintype T] {Q : Parameters I T p} {i : I} {s : Fin h}

/-- A formal factor with the diagonal residue-unit action. The only
multiplication map needed for this unramified chart is [p]. -/
def UnramifiedAxis (Q : Parameters I T p) (i : I) (d : ℕ → ℕ) (s : Fin h) : Prop :=
  ∃ (D : Coord h d → MvPowerSeries I ℂ_[p]) (u : I → ℂ_[p]) (ζ : ℂ_[p])
      (ha : SplitCoordinates D),
    (∀ x, D x ∈ Q.base.ring) ∧
    (∀ j, ∃ F : MvPowerSeries (Coord h d) ℂ_[p], Integral F ∧
      rescale (Pi.single i 1) (Q.u j) = rescale (Pi.single i 1) (F.subst D)) ∧
    IsPrimitiveRoot ζ (p^h-1) ∧ u i = ζ ^ (p ^ s.val) ∧
    (∀ x, rescale u (D x) = C (rowAction d ζ x) * D x) ∧
    Preserves D ha.origin (fun _ => (p : ℂ_[p]))

theorem UnramifiedAxis.wild (H : UnramifiedAxis Q i d s) (hd : ∀ t : Fin h, d t ≤ 1) :
    WildAxis Q i 1 d s := by
  obtain ⟨D,u,ζ,ha,hs,hq,hζ,hu,hz,hp⟩ := H
  apply RowChart.axis (D := D) (v := fun _ => (p : ℂ_[p])) (u := u) (ζ := ζ)
  refine ⟨one_pos,ha,hs,hq,hζ,hu,hz,?_,?_,?_,hp,hp⟩
  · rw [Nat.cast_one,div_one,Real.rpow_neg_one,norm_p_eq_inv]
  · intro t n hn
    exact False.elim ((not_lt.mpr (hd t)) (by omega))
  · intro t ht
    exact ⟨fun _ => p,fun _ => rfl,fun _ _ => ⟨⟨0,ht⟩,rfl⟩⟩

end Colmez.Local.Good
