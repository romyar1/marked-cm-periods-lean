import ColmezArithmetic.SeparationFiber

/-!
# Long marks in the induced CM type

A fibre over the original chosen embedding consists entirely of chosen
embeddings of the induced type. This gives the precise number of long
marks and uniform two-sided bounds on the number of infinite places.
-/

noncomputable section
open New NumberField InfinitePlace IsCyclotomicExtension Polynomial
open scoped Classical
namespace Colmez

variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
  [Algebra F E]

/-- Places with the same restriction to F and the same lower cyclotomic
coordinate as the reference place. -/
def MarkPlaces (F : Type) [Field F] [Algebra F E] (v : InfinitePlace E) (z : E) :=
  {u : InfinitePlace E // (Φ u).comp (algebraMap F E) = (Φ v).comp (algebraMap F E) ∧
    Φ u z = Φ v z}

private theorem chosen_of_fixed_restriction (h : TypeExtends (algebraMap F E))
    {σ : E →+* ℂ} {v : InfinitePlace E}
    (he : σ.comp (algebraMap F E) = (Φ v).comp (algebraMap F E)) :
    Φ (InfinitePlace.mk σ) = σ := by
  have hr : (Φ (InfinitePlace.mk σ)).comp (algebraMap F E) = σ.comp (algebraMap F E) := by
    rw [h.chosen, comap_mk, he, ← comap_mk, mk_Φ, h.chosen]
  rcases mk_eq_iff.mp (mk_Φ (InfinitePlace.mk σ)) with hσ | hσ
  · exact hσ
  · exfalso
    apply IsTotallyComplex.complexEmbedding_not_isReal (σ.comp (algebraMap F E))
    rw [ComplexEmbedding.isReal_iff, ← hr, ← ComplexEmbedding.conjugate_comp, hσ, hr]

/-- Restricting to the chosen CM type does not change the fibre. -/
def markEquiv (h : TypeExtends (algebraMap F E)) (v : InfinitePlace E) (z : E) :
    MarkPlaces F v z ≃ MarkFiber F (Φ v) z where
  toFun u := ⟨Φ u.val, u.property⟩
  invFun σ := ⟨InfinitePlace.mk σ.val, by
    rw [chosen_of_fixed_restriction h σ.property.1]
    exact σ.property⟩
  left_inv u := Subtype.ext (mk_Φ u.val)
  right_inv σ := Subtype.ext (chosen_of_fixed_restriction h σ.property.1)

/-- A generator of order n gives an extension of degree at most n. -/
theorem cyclotomic_finrank_le {n : ℕ} [NeZero n] {ζ : E} (hz : IsPrimitiveRoot ζ n)
    (hg : Algebra.adjoin F {ζ} = ⊤) : Module.finrank F E ≤ n := by
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := F) ζ) hg
  rw [B.finrank, ← B.natDegree_minpoly, show B.gen = ζ from rfl]
  have h := minpoly.min F ζ (monic_X_pow_sub_C 1 (NeZero.ne n)) (by simp [hz.pow_eq_one])
  exact natDegree_le_of_degree_le (h.trans_eq (degree_X_pow_sub_C (NeZero.pos n) 1))

namespace RefinedBottom
open Scales
variable {d : BottomData K F} (b : RefinedBottom d) {x : ℕ} {ζ : E}

/-- The exact cardinality above any compatible reference coordinate.
This also works at the coarser modulus Q, with all T extensions. -/
theorem mark_card (he : TypeExtends (algebraMap F E)) (v : InfinitePlace E)
    (hz : IsPrimitiveRoot ζ (q b.Q x)) (hg : Algebra.adjoin F {ζ} = ⊤)
    {c t : ℕ} (hc : 0 < c) (ht : c * t = T x) :
    Nat.card (MarkPlaces F v (ζ ^ t)) = t := by
  have : NeZero (q b.Q x) := ⟨(q_pos b.Q_pos x).ne'⟩
  have : NeZero (b.Q * c) := ⟨(Nat.mul_pos b.Q_pos hc).ne'⟩
  rw [Nat.card_congr (markEquiv he v (ζ ^ t))]
  apply markFiber_card (m := b.Q * c) _ hz hg
  · rw [q, ← ht]
    ac_rfl
  · exact d.abelian.trans (b.base_dvd.trans (dvd_mul_right _ _))
  · exact fun p hp hn => ((b.stage_support hp).mp hn).trans (dvd_mul_right _ _)

/-- The long marks have cardinality A. The total number f satisfies
T ≤ f ≤ f₀ Q D A, with f₀ the fixed number of infinite places of F. -/
theorem mark_bounds (he : TypeExtends (algebraMap F E)) (v : InfinitePlace E)
    (hz : IsPrimitiveRoot ζ (q b.Q x)) (hg : Algebra.adjoin F {ζ} = ⊤)
    (hcount : D x * A x = T x) :
    Nat.card (MarkPlaces F v (ζ ^ A x)) = A x ∧
    T x ≤ Fintype.card (InfinitePlace E) ∧
    Fintype.card (InfinitePlace E) ≤ Fintype.card (InfinitePlace F) * b.Q * D x * A x := by
  have : NeZero (q b.Q x) := ⟨(q_pos b.Q_pos x).ne'⟩
  refine ⟨b.mark_card he v hz hg (D_pos x) hcount, ?_, ?_⟩
  · have hh := b.mark_card he v hz hg (c := 1) (t := T x) one_pos (one_mul _)
    rw [← Nat.card_eq_fintype_card, ← hh]
    exact Nat.card_le_card_of_injective (fun u : MarkPlaces F v (ζ ^ T x) => u.val)
      Subtype.val_injective
  · have hh := Nat.mul_le_mul_left (Module.finrank ℚ F) (cyclotomic_finrank_le hz hg)
    rw [Module.finrank_mul_finrank, finrank_eq_two_mul_card_infinitePlace E,
      finrank_eq_two_mul_card_infinitePlace F, q, ← hcount] at hh
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    exact hh.trans_eq (by unfold Core.numInfPlaces; ac_rfl)

end RefinedBottom
end Colmez
