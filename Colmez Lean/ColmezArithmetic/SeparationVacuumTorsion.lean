import Lib.Weil.Construction.ThetaDictionary

/-!
# Rational displacements modulo four times a denominator

These estimates are algebraic identities. No continuity of a field
automorphism of the complex numbers is used. At the two-adic places
the factor four kills both the lattice sign and the half pairing.
-/

noncomputable section
open New New.Space New.stdLattice NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Vacuum
variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

def Approximates (x : n → 𝔸f E) (N : ℕ) (u : n → E) : Prop :=
  ∃ y ∈ stdLattice E n, finiteImage u = x + (4 * N) • y

omit [WeilData E] in
theorem denominator (x : n → 𝔸f E) : ∃ N : ℕ, N ≠ 0 ∧ N • x ∈ stdLattice E n := by
  obtain ⟨N,hN,h⟩ := exists_forall_mul_mem_Ô x
  exact ⟨N,hN,fun i => by simpa only [Pi.smul_apply, nsmul_eq_mul] using h i⟩

theorem rational_approx (x : n → 𝔸f E) {N : ℕ} (hN : N ≠ 0) :
    ∃ u : n → E, Approximates x N u := by
  let m := 4 * N
  let z := (m : E)⁻¹ • x
  have hm : (m : E) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by decide : 4 ≠ 0) hN
  have he : m • z = x := by rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ hm]
  have ho : IsOpen {v : n → 𝔸f E | v - z ∈ stdLattice E n} :=
    isOpen_stdLattice.preimage (continuous_sub_right z)
  obtain ⟨v,hv⟩ := denseRange_finiteImage.exists_mem_open ho ⟨z, by simp⟩
  refine ⟨m • v, finiteImage v - z, hv, ?_⟩
  change finiteImage (m • v) = x + m • (finiteImage v - z)
  rw [map_nsmul, smul_sub, he, add_sub_cancel]

omit [WeilData E] in
private theorem half_pairing {N : ℕ} {x y : n → 𝔸f E} (hx : N • x ∈ stdLattice E n)
    (hy : y ∈ stdLattice E n) : half * star ((4 * N) • y) ⬝ᵥ x ∈ Ô E := by
  have he : half * star ((4 * N) • y) ⬝ᵥ x = 2 * (star y ⬝ᵥ (N • x)) := by
    rw [star_nsmul, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    linear_combination 2 * (N : 𝔸f E) * (star y ⬝ᵥ x) * two_mul_half (E := E)
  rw [he, two_mul]
  exact add_mem (star_dotProduct_mem hx hy) (star_dotProduct_mem hx hy)

variable [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)

theorem rho_approx {N : ℕ} {x : n → 𝔸f E} {u : n → E}
    (hx : N • x ∈ stdLattice E n) (hu : Approximates x N u) (c : ℂ) :
    V.ϱ (finVec (finiteImage u)) (c • V.vacElem) = V.ϱ (finVec x) (c • V.vacElem) := by
  obtain ⟨y,hy,he⟩ := hu
  let z := (4 * N) • y
  have hz : z ∈ stdLattice E n := nsmul_mem hy _
  have hs : semichar z = 1 := by
    unfold semichar
    rw [mul_assoc]
    exact selfDualAddChar_eq_one_of_mem (mul_mem traceOneAdele_mem
      (half_pairing (N := N) (nsmul_mem hz _) hy))
  have hp : selfDualAddChar E (half * star z ⬝ᵥ x) = 1 :=
    selfDualAddChar_eq_one_of_mem (half_pairing hx hy)
  rw [he]
  change V.ϱ (finVec (x + z)) _ = _
  calc
    _ = V.ϱ (finVec x) (V.finHeisenbergOp z (c • V.vacElem)) := by
      simp only [finHeisenbergOp, hs, one_smul, rho_finVec_rho_finVec, hp]
    _ = _ := by rw [map_smul, finHeisenbergOp_vacElem hz]

theorem entire_approx [V.IsStd] {N : ℕ} {x : n → 𝔸f E} {u : n → E}
    (hx : N • x ∈ stdLattice E n) (hu : Approximates x N u) (c : ℂ) :
    entireTheta (V.ϱ (finVec x) (c • V.vacElem)) =
      ratShift (-u) (entireTheta (c • V.vacElem)) := by
  rw [← rho_approx V hx hu, V.entireTheta_rho]

end Colmez.Vacuum
