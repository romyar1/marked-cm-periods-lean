import ColmezArithmetic.GoodCotangent

/-!
# Checking the integral cotangent span on Lie coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse

variable {I T S : Type} [Fintype T] [Fintype S] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {D : S → MvPowerSeries I ℂ_[p]} {r : I → ℂ_[p]}

omit [Fintype S] in
theorem jacobian_lift {A : S → MvPowerSeries T (valRingCp p)}
    (hd : ∀ x, (D x).constantCoeff = 0) (hA : ∀ x, (seriesToCp (A x)).subst P.u = D x) :
    jac D = (jac A).map (valRingCp p).subtype * jac P.u := by
  have h₀ : ∀ x, (seriesToCp (A x)).constantCoeff = 0 := by
    intro x
    rw [← origin_subst P.u P.zero,hA,hd]
  have he : jac (fun x => seriesToCp (A x)) = (jac A).map (valRingCp p).subtype := by
    ext x t
    simp only [jac_apply,Matrix.map_apply,seriesToCp,coeff_map]
  rw [← he,← jac_subst h₀ P.zero]
  simp only [hA]

/-- The cotangent condition may be checked directly on the
original Lie variables. No choice of integral presentation appears
in the first-order matrix equality. -/
theorem cotangentGenerators_of_span [Fintype I] [DecidableEq T] (J : Matrix I T ℂ_[p])
    (hJ : jac P.u * J = 1) (hr : ∀ j, rescale r (P.u j) ∈ functions P.u P.zero)
    (hd : ∀ x, (D x).constantCoeff = 0) (hu : ∀ x, D x ∈ functions P.u P.zero)
    (L : Matrix T S (valRingCp p))
    (hL : jac (fun j => rescale r (P.u j)) = L.map (valRingCp p).subtype * jac D) :
    CotangentGenerators P r D := by
  choose R hR using fun j => (mem_iff _ _).mp (hr j)
  choose A hA using fun x => (mem_iff _ _).mp (hu x)
  refine ⟨R,A,L,hR,hA,?_⟩
  have he := congrArg (fun M => M * J) hL
  have hz : ∀ j, (rescale r (P.u j)).constantCoeff = 0 := fun j => by simp [P.zero]
  change jac (fun j => rescale r (P.u j)) * J = (L.map (valRingCp p).subtype * jac D) * J at he
  rw [jacobian_lift (P := P) hz hR,jacobian_lift (P := P) hd hA,Matrix.mul_assoc,hJ,
    Matrix.mul_one,Matrix.mul_assoc,Matrix.mul_assoc,hJ,Matrix.mul_one,← Matrix.map_mul] at he
  ext i j
  exact congrArg (fun M => M i j) he

end Colmez.Local.Good
