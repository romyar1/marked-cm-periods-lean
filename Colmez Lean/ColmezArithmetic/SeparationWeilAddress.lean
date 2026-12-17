import ColmezArithmetic.SeparationModelTorsion
import ColmezArithmetic.SeparationVacuumPhases

/-!
# The Weil pairing at two finite addresses

A rational approximation at level N gives a division point with the
specified address. Computing the Riemann phase on those points only
uses the values of the addresses modulo the integral lattice.
-/
noncomputable section
open New New.Space New.stdLattice NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Vacuum.WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ}

theorem rational_of_division (hN : N ≠ 0) {v : TorusSpace E}
    (hv : N • v ∈ realLattice E Unit) :
    ∃ u : Unit → E, realImage u = v ∧ N • finiteImage u ∈ stdLattice E Unit := by
  obtain ⟨a,ha,he⟩ := mem_realLattice.mp hv
  let u := (N : E)⁻¹ • a
  have hu : N • u = a := by
    rw [← Nat.cast_smul_eq_nsmul E]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN) _
  refine ⟨u,?_,?_⟩
  · apply smul_right_injective (TorusSpace E) (Nat.cast_ne_zero (R := ℂ) |>.mpr hN)
    change (N : ℂ) • realImage u = (N : ℂ) • v
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← he]
    exact (map_nsmul realImageHom N u).symm.trans (congrArg realImageHom hu)
  · rw [← map_nsmul,hu]
    exact mem_idealLattice.mp ha

theorem division_of_approx {x : Unit → 𝔸f E} {u : Unit → E}
    (hx : N • x ∈ stdLattice E Unit) (hu : Approximates x N u) :
    N • realImage u ∈ realLattice E Unit := by
  refine mem_realLattice.mpr ⟨N • u,?_,map_nsmul realImageHom N u⟩
  obtain ⟨y,hy,he⟩ := hu
  rw [mem_idealLattice,map_nsmul,he,smul_add]
  exact add_mem hx (nsmul_mem (nsmul_mem hy _) _)

theorem phase_address {x y : Unit → 𝔸f E} {u v : Unit → E}
    (hx : N • x ∈ stdLattice E Unit) (hy : N • y ∈ stdLattice E Unit)
    (hu : Approximates x N u) (hv : Approximates y N v) :
    (fockForm _).riemannPhase (N • realImage u) (realImage v) =
      selfDualAddChar E (star y ⬝ᵥ (N • x)) := by
  have hh : N • finiteImage u ∈ stdLattice E Unit := by
    obtain ⟨a,ha,hu⟩ := hu
    rw [hu,smul_add]
    exact add_mem hx (nsmul_mem (nsmul_mem ha _) _)
  have he : realImage (N • u) = N • realImage u := map_nsmul realImageHom _ _
  rw [← he,RealComplexForm.riemannPhase,coe_fourierChar_eq_exp]
  change ratPhase (N • u) v = _
  rw [ratPhase_eq,map_nsmul]
  obtain ⟨b,hb,hv⟩ := hv
  rw [hv,star_add,add_dotProduct,AddChar.map_add_eq_mul,
    selfDualAddChar_eq_one_of_mem (star_dotProduct_mem hh (nsmul_mem hb (4*N))),mul_one]
  obtain ⟨a,ha,hu⟩ := hu
  have hm : star y ⬝ᵥ (N • ((4*N) • a)) ∈ Ô E := by
    rw [dotProduct_smul,← smul_dotProduct,← star_nsmul]
    exact star_dotProduct_mem (nsmul_mem ha (4*N)) hy
  rw [hu,smul_add,dotProduct_add,AddChar.map_add_eq_mul,
    selfDualAddChar_eq_one_of_mem hm,mul_one]

end Colmez.Vacuum.WeilComparison
