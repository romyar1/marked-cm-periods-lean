import ColmezArithmetic.RankRegroupSum

/-!
# Common denominator and mass for a genuine pair tensor sum

The number of positions is twice the number of joint factors. The
product of all common scalars remains outside the integral coefficients,
and the sum over the original set is performed before estimating mass.
-/
noncomputable section
open New Finset Colmez.Seesaw
open scoped Classical TensorProduct
namespace Colmez.RankChain
variable (S : ℕ → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {U : Type} [Fintype U] {T : ℕ → Type} [∀ j, Fintype (T j)] {p n Z : ℕ}

theorem regroup_clear (e : 2*p = n) (hz : 0 < Z) (hu : Fintype.card U ≤ Z^n)
    (d : U → ∀ j, Joint S j) (f : ∀ j, T j → Joint S j)
    (F : (∀ i : Fin p, T i) → ∀ j, Joint S j) (hf : ∀ t (i : Fin p), F t i = f i (t i))
    (c : Fin p → ℂ)
    (h : ∀ u (i : Fin p), ∃ a : T i → ℂ, (∀ t, IsIntegral ℤ ((Z : ℂ)^4 * a t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (a t)‖ ≤ 1) ∧ d u i = c i • ∑ x, a x • f i x) :
    ∃ w : (∀ i : Fin p, T i) → ℂ, (∀ t, IsIntegral ℤ (w t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (w t)‖ ≤ (Z : ℝ)^(3*n)) ∧
      ∑ u, regroup (S := S) d e u =
        ((∏ i, c i) * ((Z : ℂ)^(2*n))⁻¹) • ∑ t, w t • regroup (S := S) F e t := by
  choose a ha hm hd using h
  have hcard : 2 * Fintype.card (Fin p) = n := by rw [Fintype.card_fin,e]
  refine ⟨cleared Z n a,cleared_integral hcard a ha,fun σ ↦ cleared_mass hu a σ
    (fun u j ↦ hm u j σ),?_⟩
  have he := cleared_expansion hz n a (regroup (S := S) F e)
    (LinearMap.id (R := ℂ)) (∏ i, c i)
  exact (sum_congr rfl fun u _ ↦ regroup_expansion S e d f F hf c (a u) u (hd u)).trans he

end Colmez.RankChain
