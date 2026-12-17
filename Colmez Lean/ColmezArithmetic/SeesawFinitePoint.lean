import ColmezArithmetic.RankLevels
import ColmezArithmetic.SeesawLevels
import ColmezArithmetic.SeparationAuxiliary

/-!
# The two principal cosets of a moving finite residue datum

The value after translation depends just on the two principal
cosets. This holds for arbitrary translates, before imposing compact
support and without requiring the output to be a pure tensor.
-/
noncomputable section
open New New.Exchange New.Space New.Seesaw NumberField
open scoped Classical
namespace Colmez.Seesaw

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {s' : m → ℤˣ} (V : Space E n s) (V' : Space E m s')
    {𝔪 : Modulus E} {b : ℕ} (u : Auxiliary 𝔪 b) (o H i : ℕ)
    (Ψ : Matrix m n 𝔪.ResidueRing → ℂ)

theorem finite_fixed {k : Gf E n} {k' : Gf E m}
    (hk : k ∈ 𝔪.levelOfSubgroup ⊥) (hk' : k' ∈ 𝔪.levelOfSubgroup ⊥) :
    liftWeilFin (u.μ o H i) (k,k') (vacuumDatum V V' 𝔪 Ψ) = vacuumDatum V V' 𝔪 Ψ := by
  have h := RankChain.principal_datum_fixed V V' 𝔪 (a := rankTwist (u.μ o H i))
    (u.left_weight o H i _) (u.left_weight o H i _) (u.off_pow i) (u.off_pow i)
    Ψ Fock.vacVector hk hk'
  have hv : modDatum V V' 𝔪 Ψ Fock.vacVector = (vacuumDatum V V' 𝔪 Ψ).val :=
    projReal_eq_self_of_mem_finitePart (vacuumDatum V V' 𝔪 Ψ).property
  rw [hv] at h
  exact Subtype.ext h

def finitePoint (x : Gf E n ⧸ 𝔪.levelOfSubgroup ⊥)
    (y : Gf E m ⧸ 𝔪.levelOfSubgroup ⊥) : (V.hom V').finitePart :=
  liftWeilFin (u.μ o H i) (x.out,y.out) (vacuumDatum V V' 𝔪 Ψ)

theorem finitePoint_apply (x : Gf E n) (y : Gf E m) :
    finitePoint V V' u o H i Ψ x y = liftWeilFin (u.μ o H i) (x,y) (vacuumDatum V V' 𝔪 Ψ) := by
  let x' := (x : Gf E n ⧸ 𝔪.levelOfSubgroup ⊥).out
  let y' := (y : Gf E m ⧸ 𝔪.levelOfSubgroup ⊥).out
  have hx : x⁻¹ * x' ∈ 𝔪.levelOfSubgroup ⊥ := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  have hy : y⁻¹ * y' ∈ 𝔪.levelOfSubgroup ⊥ := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  have he : (x',y') = (x,y) * (x⁻¹ * x',y⁻¹ * y') := by simp
  change liftWeilFin (u.μ o H i) (x',y') (vacuumDatum V V' 𝔪 Ψ) = _
  rw [he, map_mul, mul_apply_eq_comp, finite_fixed V V' u o H i Ψ hx hy]

end Colmez.Seesaw
