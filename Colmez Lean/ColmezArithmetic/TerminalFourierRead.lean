import ColmezArithmetic.TerminalFourierTensor
import ColmezArithmetic.TerminalFrequencySum

/-!
# Class sums after a change of coefficients and a Weyl action

Integral values on all simultaneous modes suffice. The tensor identity
is transported by a field isomorphism, with no continuity hypothesis.
-/
noncomputable section
open New Finset
open scoped Classical
namespace Colmez.Terminal

variable {N f t b : ℕ} [Fact N.Prime] (ι : ℂ ≃+* PadicAlgCl N) {I J V : Type}
    [AddCommGroup V] [Module ℂ V]
    (A : Module.End (PadicAlgCl N) (J → PadicAlgCl N))

def extendValues : (J → ℂ) →ₛₗ[ι.toRingHom] (J → PadicAlgCl N) where
  toFun u := A (ι ∘ u)
  map_add' u v := by
    rw [show ι ∘ (u + v) = ι ∘ u + ι ∘ v from funext fun _ => map_add ι _ _, map_add]
  map_smul' z u := by
    rw [show ι ∘ (z • u) = ι z • (ι ∘ u) from funext fun _ => map_mul ι _ _, map_smul]
    rfl

variable [Fintype I] (r : ℕ → ℕ) (χ : AddChar (Fin f → ZMod N) ℂ)
    (e : ∀ j, Column N f (r j)) (w : I → ℂ) (L : I → V →ₗ[ℂ] (J → ℂ))
    (u : I → V) (U : I → Frequencies N f (2*t) r → V)

theorem expanded_read (hχ : ∀ p, ∃ x, χ (Pi.single p x) ≠ 1) (hr : ∀ j < 2*t, r j ≤ b)
    (hw : ∀ i, ‖ι (w i)‖ ≤ 1)
    (hu : ∀ i, u i = ∑ y : Frequencies N f (2*t) r, (∏ j : Fin (2*t), frequency χ (y j) (e j)) • U i y)
    (hU : ∀ i y k, ‖A (ι ∘ L i (U i y)) k‖ ≤ 1) :
    Nonempty (ClassSum N t f b (A (ι ∘ ∑ i, w i • L i (u i)))) := by
  let T := I × Frequencies N f (2*t) r
  let R := extendValues ι A
  let a (q : T) := ι (w q.1) • R (L q.1 (U q.1 q.2))
  refine frequency_sum (readChar ι χ) (read_nontrivial ι χ hχ) (fun i => r i)
    (fun i => hr _ i.isLt) (fun i => e i) (fun q : T => q.2) _ a ?_ ?_
  · intro q k
    simp only [a, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hU _ _ _)
  · change R _ = _
    rw [Fintype.sum_prod_type, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hu i, map_sum, Finset.smul_sum, map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [(L i).map_smul, smul_comm (w i), R.map_smulₛₗ, R.map_smulₛₗ]
    change ι (∏ j : Fin (2*t), frequency χ (y j) (e j)) • (ι (w i) • R (L i (U i y))) = _
    simp only [map_prod, read_frequency, a]

end Colmez.Terminal
