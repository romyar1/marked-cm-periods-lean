import ColmezArithmetic.GoodSplitJacobian

/-!
# A tangent splitting from the rank of the projector
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse

variable {I T S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype T]
    {p : ℕ} [Fact p.Prime] {P : Parameters I T p} {D : S → MvPowerSeries I ℂ_[p]}
    {hd : ∀ x, (D x).constantCoeff = 0} {r : I → ℂ_[p]}

/-- If the original chart separates tangent directions, smooth
pullback through a projection of at least the factor's dimension
forces the factor's tangent map to be split surjective. -/
theorem jacobian_of_pullback (L : Matrix I T ℂ_[p]) (hl : L * jac P.u = 1)
    (hp : ∀ j, rescale r (P.u j) ∈ functions D hd)
    (κ : S → I) (hk : Function.Injective κ) (hr : ∀ x, r (κ x) = 1) :
    ∃ J : Matrix I S ℂ_[p], jac D * J = 1 := by
  choose G hG using fun i => (mem_iff _ _).mp (hp i)
  let g := fun i => seriesToCp (G i)
  have hg : ∀ i, (g i).constantCoeff = 0 := by
    intro i
    unfold g
    rw [← origin_subst D hd,hG]
    simp [P.zero]
  have he : (jac g * jac D).submatrix id κ = (jac P.u).submatrix id κ := by
    rw [← jac_subst hg hd]
    ext j x
    simp only [Matrix.submatrix_apply,id_eq,jac_apply,g,hG,coeff_rescale]
    rw [Finsupp.prod_single_index (h := fun t n => r t ^ n) (pow_zero _),pow_one,hr,one_mul]
  let A := L.submatrix κ id * jac g
  let K := (1 : Matrix I I ℂ_[p]).submatrix (Equiv.refl I) κ
  have hK (M : Matrix T I ℂ_[p]) : M * K = M.submatrix id κ :=
    Matrix.mul_submatrix_one (Equiv.refl I) κ M
  have hleft : A * (jac D * K) = 1 := by
    unfold A
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (jac g),hK,he,← hK,← Matrix.mul_assoc]
    have hw : L.submatrix κ id * jac P.u = (1 : Matrix I I ℂ_[p]).submatrix κ id := by
      rw [← hl]
      ext j x
      rfl
    rw [hw]
    ext j x
    simp [K,Matrix.mul_apply,Matrix.one_apply,hk.eq_iff]
  exact ⟨K * A,by rw [← Matrix.mul_assoc]; exact mul_eq_one_comm.mp hleft⟩

end Colmez.Local.Good
