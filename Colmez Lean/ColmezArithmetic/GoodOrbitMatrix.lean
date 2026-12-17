import ColmezArithmetic.GoodOrbitSpan
import ColmezArithmetic.GoodWildEquivariance

/-!
# Projection of one cyclic CM differential to all residue rows
-/

noncomputable section
namespace Colmez.Local.Good

open New Finset Tate.LeadingCoefficient
open scoped Classical

variable {I T A : Type} [Fintype T] [Fintype I] [DecidableEq I] {p h : ℕ} [Fact p.Prime]

/-- On each residue row, integral interpolation in the chosen
uniformizer turns the orbit of one differential into a list of at
most the row length many generators. Their integral span gives the
whole projected Jacobian. -/
theorem CyclicDifferential.matrix {J : Matrix T I ℂ_[p]} {α : A → I → ℂ_[p]}
    (H : CyclicDifferential J α) {d : ℕ → ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hh : 0 < h) (S : Fin h → Finset I) {r u v : I → ℂ_[p]}
    (hf : ∀ i, (r i = 0 ∧ u i = 0) ∨ ∃ t : Fin h,
      i ∈ S t ∧ r i = 1 ∧ u i = ζ ^ (p ^ t.val))
    (hc : ∀ t : Fin h, ∀ a, ∃ c : Fin (d t) → valRingCp p, ∀ i ∈ S t,
      α a i = ∑ k, (c k : ℂ_[p]) * v i ^ k.val) :
    ∃ (W : Matrix (Fin h) T (valRingCp p)) (L : Matrix T (Coord h d) (valRingCp p)),
      J * Matrix.diagonal r =
        L.map (valRingCp p).subtype * cyclicTangent d u v ζ (W.map (valRingCp p).subtype * J) := by
  obtain ⟨w,hw⟩ := H
  choose c hC using fun j t => orbit_row (hc t) (hw j)
  let W := Matrix.of fun (_ : Fin h) j => w j
  let L := Matrix.of fun j (x : Coord h d) => c j x.1 x.2
  have he (t : Fin h) (i : I) :
      (W.map (valRingCp p).subtype * J) t i = differential J w i := by
    rw [Matrix.mul_apply]
    rfl
  have hn : ζ ≠ 0 := (hζ.isUnit (Nat.sub_pos_of_lt
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.ne')).ne').ne_zero
  refine ⟨W,L,?_⟩
  ext j i
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  rcases hf i with ⟨hr,hu⟩ | ⟨t,ht,hr,hu⟩
  · rw [hr,mul_zero]
    symm
    apply sum_eq_zero
    intro x _
    simp [cyclicTangent,hu,(pow_ne_zero _ hn).symm]
  rw [hr,mul_one,Fintype.sum_sigma,sum_eq_single t]
  · simp only [Matrix.map_apply,L,Matrix.of_apply,cyclicTangent,hu,he,↓reduceIte]
    exact hC j t i ht
  · intro s _ hne
    have hs : u i ≠ ζ ^ (p ^ s.val) := fun h' => hne (row_separated hζ (h'.symm.trans hu))
    simp [cyclicTangent,hs]
  · simp

end Colmez.Local.Good
