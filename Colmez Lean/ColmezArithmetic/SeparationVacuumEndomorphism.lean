import ColmezArithmetic.SeparationVacuumSingleStage

/-!
# The integral endomorphism on the uniformising vector space

Multiplication by an algebraic integer preserves the lattice.
The norm equation identifies the pulled Hermitian forms and the
same equality holds on the conjugate fibre.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {E : Type} [Field E] [CMType E]

def diagonal (a : 𝓞 E) : TorusSpace E →L[ℂ] TorusSpace E :=
  ContinuousLinearMap.pi fun i => (Φ i.1 (a : E)) • ContinuousLinearMap.proj i

theorem diagonal_apply (a : 𝓞 E) (v : TorusSpace E) (i : InfinitePlace E × Unit) :
    diagonal a v i = Φ i.1 (a : E) * v i := rfl

theorem diagonal_lattice [WeilData E] (a : 𝓞 E) {z : TorusSpace E}
    (hz : z ∈ realLattice E Unit) : diagonal a z ∈ realLattice E Unit := by
  obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hz
  refine mem_realLattice.mpr ⟨(a : E) • γ,smul_mem_idealLattice
    (algebraMap_mem_Ô.mpr a.prop) hγ,?_⟩
  funext i
  rw [diagonal_apply,realImage_apply,realImage_apply,Pi.smul_apply,smul_eq_mul,
    map_mul,mul_div_assoc]

theorem diagonal_norm (a : 𝓞 E) (b : ℕ) (ha : (a : E) * star (a : E) = ((b ^ 2 : ℕ) : E))
    (z : TorusSpace E) :
    pullForm (multiplication E b) (fockForm _) z z =
      pullForm (multiplication E 1) (fockForm _) (diagonal a z) (diagonal a z) := by
  change fockForm _ ((2 * b) • z) ((2 * b) • z) =
    fockForm _ ((2 * 1 : ℕ) • diagonal a z) ((2 * 1 : ℕ) • diagonal a z)
  rw [fockForm_apply,fockForm_apply,dotProduct,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Φ i.1 (a : E) * star (Φ i.1 (a : E)) = (b : ℂ) ^ 2 := by
    rw [← map_star_complex,← map_mul,ha,map_natCast,Nat.cast_pow]
  simp only [Pi.star_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,diagonal_apply,star_mul',
    star_natCast,star_ofNat,star_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linear_combination -4 * star (z i) * z i * he

theorem arcTaylor_mul (f : TorusSpace E → ℂ) (s : InfinitePlace E → ℂ)
    (v : TorusSpace E) (c : ℂ) :
    arcTaylor (c • f) s v = c • arcTaylor f s v := by
  let g : ℂ → ℂ := fun z => f (fun i => s i.1 * (z * v i))
  change taylorAtZero (c • g) = c • taylorAtZero g
  ext n
  simp only [coeff_taylorAtZero,map_smul,iteratedDeriv_const_smul_field,smul_eq_mul,
    mul_div_assoc]

end Colmez.Vacuum
