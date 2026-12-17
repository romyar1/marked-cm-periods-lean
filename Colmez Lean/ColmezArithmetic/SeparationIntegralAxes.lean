import ColmezArithmetic.SeparationSeedUniform
import ColmezArithmetic.DiagonalPeriods

/-!
# From the marked coordinate axes to the full exponential

Rescale each marked axis by the ratio of the Hodge period to the
prescribed tangent coordinate. Additivity determines the exponential
on the product of the axes. The same change of coordinates intertwines
the diagonal CM actions.
-/
noncomputable section
open New New.Arakelov New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Axis
variable {F : Type} [Field F] [CMType F] {I : Type} [Fintype I] {n : ℕ}
    (e : InfinitePlace F ≃ I) (i : I ≃ Fin n)
    {t : Fin n → ℂ} {s : I → ℂ} (ht : ∀ k, t k ≠ 0) (hs : ∀ j, s j ≠ 0)

def linear : TorusSpace F ≃L[ℂ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z k => (t k / s (i.symm k)) * z (e.symm (i.symm k),())
    invFun := fun w v => (s (e v.1) / t (i (e v.1))) * w (i (e v.1))
    left_inv := by
      intro z
      funext v
      rcases v with ⟨v,⟨⟩⟩
      simp only [Equiv.symm_apply_apply]
      field_simp [ht,hs]
    right_inv := by
      intro w
      funext k
      simp only [Equiv.apply_symm_apply]
      field_simp [ht,hs]
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm] }

omit [Fintype I] in
theorem linear_apply (z : TorusSpace F) (k : Fin n) :
    linear e i ht hs z k = t k / s (i.symm k) * z (e.symm (i.symm k),()) := rfl

omit [Fintype I] in
set_option maxHeartbeats 750000 in
theorem linear_axis [DecidableEq I] (j : I) (z : ℂ) :
    linear e i ht hs (scaled e s (z • Pi.single j 1)) =
      z • (Matrix.diagonal t).mulVec (Pi.single (i j) 1) := by
  funext k
  obtain ⟨a,rfl⟩ := i.surjective k
  rw [linear_apply]
  by_cases ha : a = j
  · subst a
    simp [scaled]
    field_simp [hs]
  · simp [ha,scaled]

include hs in
theorem decompose [DecidableEq I] (z : TorusSpace F) :
    ∑ j : I, scaled e s ((z (e.symm j,()) / s j) • Pi.single j 1) = z := by
  funext v
  rcases v with ⟨v,⟨⟩⟩
  rw [Finset.sum_apply,Finset.sum_eq_single (e v)]
  · simp [scaled]
    field_simp [hs]
  · intro j _ h
    simp [scaled,Ne.symm h]
  · simp

theorem lift [DecidableEq I] {G : Type} [AddCommGroup G]
    (a : TorusSpace F →+ G) (b : (Fin n → ℂ) →+ G)
    (h : ∀ (j : I) (z : ℂ), a (scaled e s (z • Pi.single j 1)) =
      b (z • (Matrix.diagonal t).mulVec (Pi.single (i j) 1))) (z : TorusSpace F) :
    a z = b (linear e i ht hs z) := by
  have hd := decompose e hs z
  conv_lhs => rw [← hd]
  conv_rhs => rw [← hd]
  simp only [map_sum,h,linear_axis]

variable {L : Type} [Field L] [NumberField L]
    (d : Fin n → F →ₐ[ℚ] L) (σ : L →+* ℂ)

omit [Fintype I] in
theorem linear_action (h : ∀ v : InfinitePlace F, ∀ a : 𝓞 F, σ (d (i (e v)) a) = Φ v a)
    (a : 𝓞 F) (z : TorusSpace F) :
    linear e i ht hs (diagonal a z) =
      (Matrix.diagonal fun k => σ (d k a)).mulVec (linear e i ht hs z) := by
  funext k
  have hf := h (e.symm (i.symm k)) a
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hf
  rw [Matrix.mulVec_diagonal,hf]
  change t k / s (i.symm k) * diagonal a z (e.symm (i.symm k),()) = _
  rw [diagonal_apply,mul_left_comm]
  rfl

end Colmez.Vacuum.Axis
