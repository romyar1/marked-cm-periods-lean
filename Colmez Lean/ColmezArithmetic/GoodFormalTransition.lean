import ColmezArithmetic.GoodLatticeTransition
import ColmezArithmetic.GoodSpan

/-!
# The unit tangent lattice is independent of the smooth parameter system
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary SmoothChart Tate.FormalInverse
open scoped Classical Matrix

variable {M I T U : Type} [Fintype I] [Fintype T] [Fintype U]
    {p : ℕ} [Fact p.Prime] {P : Parameters I T p} {Q : U → MvPowerSeries I ℂ_[p]}
    {x : M → I → ℂ_[p]} {J : Matrix I T ℂ_[p]}

omit [Fintype I] in
theorem coordinate_mem (hq : ∀ i, (Q i).constantCoeff = 0) (i : U) :
    Q i ∈ functions Q hq :=
  (mem_iff Q hq).mpr ⟨X i,by simp [seriesToCp,subst_X
    (hasSubst_of_constantCoeff_zero hq)]⟩

/-- Equality of the two rings of integral power series identifies their
tangent lattices. Only the Jacobian of the target chart needs an inverse. -/
theorem coordinateLattice_of_transition [DecidableEq T] (hJ : jac P.u * J = 1)
    (hq : ∀ i, (Q i).constantCoeff = 0) (hr : P.base.ring = functions Q hq)
    (h : CoordinateLattice (fun m => jac Q *ᵥ x m)) :
    CoordinateLattice (fun m => jac P.u *ᵥ x m) := by
  have hpq (t : T) : P.u t ∈ functions Q hq := by
    rw [← hr]
    exact coordinate_mem P.zero t
  have hqp (i : U) : Q i ∈ P.base.ring := by
    rw [hr]
    exact coordinate_mem hq i
  let R : Parameters I U p := ⟨Q,hq,fun i j => by
    rw [← hr]
    exact P.base.derivative _ (hqp i) j⟩
  choose A hA using fun t => (mem_iff _ _).mp (hpq t)
  choose B hB using fun i => (mem_iff P.u P.zero).mp (hqp i)
  have he : jac P.u = (jac A).map (valRingCp p).subtype * jac Q :=
    jacobian_lift (P := R) P.zero hA
  have he' := jacobian_lift (P := P) hq hB
  have hid : (jac A).map (valRingCp p).subtype * (jac B).map (valRingCp p).subtype = 1 := by
    have ht := congrArg (fun Z => Z * J) he
    change jac P.u * J = ((jac A).map (valRingCp p).subtype * jac Q) * J at ht
    rw [hJ,he',Matrix.mul_assoc,Matrix.mul_assoc,hJ,Matrix.mul_one] at ht
    exact ht.symm
  have hw := h.transition (jac A) (jac B) hid
  rw [he]
  simp only [Matrix.mulVec_mulVec] at hw
  exact hw

end Colmez.Local.Good
