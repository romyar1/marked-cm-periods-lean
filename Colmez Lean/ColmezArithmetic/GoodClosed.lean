import ColmezArithmetic.GoodOperators

/-!
# Closedness of the ring of smooth diagonal actions
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse Filter Topology

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]

omit [Fintype T] in
/-- In fixed output degree only finitely many input monomials can
contribute. In particular, the coefficient of an endomorphism in a
fixed chart is continuous in its Lie eigenvalues. -/
theorem continuous_scaled_coeff (F : MvPowerSeries I ℂ_[p])
    {G : I → MvPowerSeries T ℂ_[p]} (hg : ∀ i, (G i).constantCoeff = 0) (b : T →₀ ℕ) :
    Continuous fun u : I → ℂ_[p] => coeff b ((rescale u F).subst G) := by
  classical
  have hf : {d : I →₀ ℕ | d.degree ≤ b.degree}.Finite := Finsupp.finite_of_degree_le _
  let D := hf.toFinset
  have he (u : I → ℂ_[p]) : coeff b ((rescale u F).subst G) =
      ∑ a ∈ D, (a.prod (fun i n => u i ^ n) * coeff a F) *
        coeff b (a.prod (fun i n => G i ^ n)) := by
    rw [coeff_subst (hasSubst_of_constantCoeff_zero hg)]
    simp only [coeff_rescale,smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro a ha
    by_contra hn
    have hlt : b.degree < a.degree := by simpa [D] using hn
    have hz := coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le (degree_le_order_monomial hg a))
    exact ha (by simp only [hz,mul_zero])
  apply (continuous_congr he).mpr
  refine continuous_finsetSum D (fun a _ => ?_)
  exact ((continuous_finsetProd a.support fun i _ =>
    (continuous_apply i).pow (a i)).mul continuous_const).mul continuous_const

variable {P : Parameters I T p} [DecidableEq I] [DecidableEq T]

theorem smoothAction_of_closure (J : Matrix I T ℂ_[p])
    (hj : J * jac P.u = 1) (hj' : jac P.u * J = 1)
    {u : I → ℂ_[p]} (hu : u ∈ closure {v | SmoothAction P v}) : SmoothAction P u := by
  obtain ⟨G,hg,_,h₁,h₂⟩ := exists_inverse P.zero hj' hj
  intro j
  have hi (b : T →₀ ℕ) : ‖coeff b ((rescale u (P.u j)).subst G)‖ ≤ 1 := by
    apply closure_minimal (s := {v | SmoothAction P v})
      (t := {v | ‖coeff b ((rescale v (P.u j)).subst G)‖ ≤ 1}) ?_
      (isClosed_le (continuous_scaled_coeff (P.u j) hg b).norm continuous_const) hu
    intro v hv
    change SmoothAction P v at hv
    obtain ⟨g,he⟩ := (mem_iff _ _).mp (hv j)
    change ‖coeff b ((rescale v (P.u j)).subst G)‖ ≤ 1
    rw [← he,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero P.zero)
      (hasSubst_of_constantCoeff_zero hg)]
    simp only [h₁,subst_self,id_eq,seriesToCp,coeff_map]
    exact mem_valRingCp.mp (coeff b g).property
  let g : MvPowerSeries T (valRingCp p) := fun b =>
    ⟨coeff b ((rescale u (P.u j)).subst G),mem_valRingCp.mpr (hi b)⟩
  have he : seriesToCp g = (rescale u (P.u j)).subst G := by
    ext b
    rw [seriesToCp,coeff_map]
    rfl
  refine (mem_iff _ _).mpr ⟨g,?_⟩
  rw [he,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg)
    (hasSubst_of_constantCoeff_zero P.zero)]
  simp only [h₂,subst_self,id_eq]

end Colmez.Local.Good
