import ColmezArithmetic.LocalInterpolation

/-!
# Detection of integral polynomial coefficients by the full p-adic disc

Apply simultaneous interpolation to the monomials in the support of
one polynomial. This also permits substitution of integral jets in
a polynomial originally tested only at scalar arguments.
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPolynomial Finset IsLocalRing

variable {p : ℕ} [Fact p.Prime] {σ : Type}

theorem monomial_independent (S : Finset (σ →₀ ℕ)) :
    LinearIndependent (ResidueField (valRingCp p)) (fun i : S =>
      (monomial i.val (1 : valRingCp p)).map (residue (valRingCp p))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have hh := congrArg (fun f : MvPolynomial σ (ResidueField (valRingCp p)) => f.coeff i.val) h
  rw [coeff_sum, sum_eq_single i] at hh
  · simpa [coeff_monomial] using hh
  · intro j _ hj
    have hne : j.val ≠ i.val := fun h' => hj (Subtype.ext h')
    simp [coeff_monomial,hne]
  · simp

theorem integral_coefficients (P : MvPolynomial σ ℂ_[p])
    (h : ∀ y : σ → valRingCp p, eval (fun i => (y i : ℂ_[p])) P ∈ valRingCp p) :
    ∀ i, P.coeff i ∈ valRingCp p := by
  classical
  obtain ⟨y, hy⟩ := interpolate
    (fun i : P.support => monomial i.val (1 : valRingCp p)) (monomial_independent _)
    (fun _ : Unit => fun i => P.coeff i.val)
  intro i
  by_cases hi : i ∈ P.support
  · have hb := hy () ⟨i,hi⟩
    rw [mem_valRingCp]
    refine hb.trans ?_
    have he := mem_valRingCp.mp (h y)
    change ‖P.eval₂ (RingHom.id ℂ_[p]) (fun i => (y i : ℂ_[p]))‖ ≤ 1 at he
    rw [eval₂_eq, ← Finset.sum_coe_sort] at he
    have hp (d : σ →₀ ℕ) : (eval y (monomial d (1 : valRingCp p)) : ℂ_[p]) =
        ∏ i ∈ d.support, (y i : ℂ_[p]) ^ d i := by
      rw [eval_monomial, one_mul]
      change (valRingCp p).subtype (∏ i ∈ d.support, y i ^ d i) = _
      rw [map_prod]
      exact Finset.prod_congr rfl (fun i _ => map_pow (valRingCp p).subtype _ _)
    simpa only [hp, RingHom.id_apply] using he
  · rw [notMem_support_iff.mp hi]
    exact zero_mem _

theorem integral_substitution {J : Type} [CommRing J] (S : Subring J)
    (φ : ℂ_[p] →+* J) (hφ : ∀ a ∈ valRingCp p, φ a ∈ S) (z : σ → J)
    (hz : ∀ i, z i ∈ S) (P : MvPolynomial σ ℂ_[p])
    (h : ∀ y : σ → valRingCp p, eval (fun i => (y i : ℂ_[p])) P ∈ valRingCp p) :
    eval₂Hom φ z P ∈ S := by
  change P.eval₂ φ z ∈ S
  rw [eval₂_eq]
  exact S.sum_mem fun d _ => S.mul_mem (hφ _ (integral_coefficients P h d))
    (S.prod_mem fun i _ => S.pow_mem (hz i) _)

end Colmez.Local.Good
