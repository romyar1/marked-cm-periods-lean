import ColmezArithmetic.SeesawAverage
import Lib.Weil.Construction.VacuumProjections

/-!
# Finite displacements before the gluing sum

Choose the translation family once by lifting the residue vectors. For
every displacement with conjugate denominator the integral error in
passing to this family only changes the vacuum by a root of unity.
The sum of translations at the auxiliary prime stays unnormalized.
-/

noncomputable section

open New New.Space New.WeilData New.stdLattice NumberField Matrix Fintype

namespace Colmez.Seesaw

variable {E J : Type} [Field E] [CMType E] [WeilData E] [Fintype J] [DecidableEq J]
    {ε : J → ℤˣ} (𝔪 : Modulus E) (V : Space E J ε)

omit [Fintype J] [DecidableEq J] [WeilData E] in
/-- Every pre-gluing displacement with the prescribed denominator is
integrally equivalent to a member of the fixed family of lifts. -/
theorem residue_representative (z : (J → 𝔪.ResidueRing) → J → Ô E)
    (hz : ∀ d, 𝔪.reduction ∘ z d = d)
    {x : J → 𝔸f E} (hx : star 𝔪.generator.val • x ∈ stdLattice E J) :
    ∃ d, x - residueDisplacement 𝔪 (z d) ∈ stdLattice E J := by
  have hstar (j : J) : 𝔪.generator.val * star (x j) ∈ Ô E := by
    simpa only [Pi.smul_apply, smul_eq_mul, star_mul', star_star] using star_mem_Ô (hx j)
  let d := fun j ↦ 𝔪.reduction ⟨_, hstar j⟩
  refine ⟨d, fun j ↦ ?_⟩
  let y := idem 𝔪.places * (𝔪.generator⁻¹.val * (z d j : 𝔸f E))
  have hy' : 𝔪.generator.val * y = idem 𝔪.places * (z d j : 𝔸f E) := by
    unfold y
    rw [mul_left_comm, ← mul_assoc 𝔪.generator.val, Units.mul_inv, one_mul]
  have hy : 𝔪.generator.val * y ∈ Ô E := by
    rw [hy']
    exact mul_mem (idem_mem_Ô _) (z d j).2
  have hsub : star (x j) - y ∈ Ô E := by
    apply (reduction_displacement 𝔪 _ _ (hstar j) hy).mp
    rw [show (⟨_, hy⟩ : Ô E) = ⟨_, idem_mem_Ô 𝔪.places⟩ * z d j from Subtype.ext hy',
      𝔪.reduction_idem_mul]
    exact (congrFun (hz d) j).symm
  change x j - star y ∈ Ô E
  simpa only [star_sub, star_star] using star_mem_Ô hsub

/-- Passing to the fixed family occurs before any gluing operator. -/
theorem residue_vacuum_phase (z : (J → 𝔪.ResidueRing) → J → Ô E)
    (hz : ∀ d, 𝔪.reduction ∘ z d = d)
    {x : J → 𝔸f E} (hx : star 𝔪.generator.val • x ∈ stdLattice E J) :
    ∃ d, ∃ ξ : ℂ, IsOfFinOrder ξ ∧ V.finHeisenbergOp x V.vacElem =
      ξ • V.finHeisenbergOp (residueDisplacement 𝔪 (z d)) V.vacElem := by
  obtain ⟨d, hd⟩ := residue_representative 𝔪 z hz hx
  let y := residueDisplacement 𝔪 (z d)
  let ξ := selfDualAddChar E (star traceOneAdele * star (x - y) ⬝ᵥ y)
  have hξ : IsOfFinOrder ξ := isOfFinOrder_ψf _
  have hne : ξ ≠ 0 := by
    intro heq
    have hn := hξ.norm_eq_one
    simp [heq] at hn
  change x - y ∈ stdLattice E J at hd
  have he := V.finHeisenbergOp_finHeisenbergOp y (x - y) V.vacElem
  rw [V.finHeisenbergOp_vacElem hd, show y + (x - y) = x by abel] at he
  refine ⟨d, ξ⁻¹, invMonoidHom.isOfFinOrder hξ, ?_⟩
  change V.finHeisenbergOp x V.vacElem = ξ⁻¹ • V.finHeisenbergOp y V.vacElem
  rw [he]
  exact (inv_smul_smul₀ hne _).symm

variable {G Q : Type} [Fintype G] [Fintype Q] [AddCommGroup Q]

/-- The operator at the auxiliary prime is a sum over the whole
gluing family. Its order does not enter the clearing denominator. -/
def vacuumGlue (a : G → J → 𝔸f E) : 𝒮 V →ₗ[ℂ] 𝒮 V :=
  ∑ g, (V.finHeisenbergOp (a g)).toLinearMap

theorem vacuumGlue_apply (a : G → J → 𝔸f E) (f : 𝒮 V) :
    vacuumGlue V a f = ∑ g, V.finHeisenbergOp (a g) f := by
  simp [vacuumGlue, LinearMap.sum_apply]

/-- Moving a point away from the auxiliary prime can be done before
applying the unnormalized gluing operator. -/
theorem vacuumGlue_comm (a : G → J → 𝔸f E) (u : J → 𝔸f E)
    (hu : ∀ g, star (a g) ⬝ᵥ u = 0) (f : 𝒮 V) :
    V.finHeisenbergOp u (vacuumGlue V a f) = vacuumGlue V a (V.finHeisenbergOp u f) := by
  rw [vacuumGlue_apply, vacuumGlue_apply, map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [finHeisenbergOp_comm, hu]
  simp


omit [DecidableEq J] [WeilData E] in
/-- The order bound also holds with the conjugate denominator on
every coordinate, as in the pre-gluing displacement space. -/
theorem conjugate_quotient_card (y : Q → J → 𝔸f E)
    (hy : ∀ i, star 𝔪.generator.val • y i ∈ stdLattice E J)
    (ha : ∀ i k, y (i+k) - (y i + y k) ∈ stdLattice E J)
    (hi : ∀ i k, y i - y k ∈ stdLattice E J → i = k) :
    card Q ∣ card 𝔪.ResidueRing ^ card J := by
  refine quotient_card_dvd 𝔪 (fun i j ↦ star (y i j)) ?_ ?_ ?_
  · intro i j
    simpa only [Pi.smul_apply, smul_eq_mul, star_mul', star_star] using star_mem_Ô (hy i j)
  · intro i k j
    simpa only [Pi.sub_apply, Pi.add_apply, star_sub, star_add] using star_mem_Ô (ha i k j)
  · intro i k h
    apply hi
    intro j
    simpa only [Pi.sub_apply, star_sub, star_star] using star_mem_Ô (h j)

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- Cost of evaluating a moved vacuum from its single zero-term
identity. The scalar `c * card Q` is independent of the projected
displacement and of all the phases. The output family only uses the
chosen residue lifts, with the full gluing operator applied last. -/
theorem projected_vacuum_cost (z : (J → 𝔪.ResidueRing) → J → Ô E)
    (hz : ∀ d, 𝔪.reduction ∘ z d = d)
    (a : G → J → 𝔸f E) (y : Q → J → 𝔸f E)
    (hy : ∀ i, star 𝔪.generator.val • y i ∈ stdLattice E J)
    (ha : ∀ i k, y (i+k) - (y i + y k) ∈ stdLattice E J)
    (hi : ∀ i k, y i - y k ∈ stdLattice E J → i = k)
    (hdisj : ∀ i g, star (y i) ⬝ᵥ a g = 0)
    (c : ℂ) (f : 𝒮 V)
    (hf : f = c • ∑ r : G × Q, V.finHeisenbergOp (a r.1 + y r.2) V.vacElem)
    (L : 𝒮 V →ₗ[ℂ] D) (x : D)
    (hx : x = 0 ∨ ∃ (ξ : ℂ) (u : J → 𝔸f E), IsOfFinOrder ξ ∧
      star 𝔪.generator.val • u ∈ stdLattice E J ∧ (∀ g, star (a g) ⬝ᵥ u = 0) ∧
      x = ξ • L (V.finHeisenbergOp u f)) :
    ∃ p : (J → 𝔪.ResidueRing) → ℂ,
      (∀ t, IsIntegral ℤ ((card 𝔪.ResidueRing : ℂ)^card J * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧
      x = (c * (card Q : ℂ)) • ∑ t, p t • L (vacuumGlue V a
        (V.finHeisenbergOp (residueDisplacement 𝔪 (z t)) V.vacElem)) := by
  let v := fun t ↦ L (vacuumGlue V a
    (V.finHeisenbergOp (residueDisplacement 𝔪 (z t)) V.vacElem))
  simp only [← Nat.cast_pow]
  apply quotient_phase_sum (conjugate_quotient_card 𝔪 y hy ha hi) v c x
  rcases hx with hzero | ⟨ξ, u, hξ, hu, hou, hmove⟩
  · exact Or.inl hzero
  have hfy : f = c • ∑ i, vacuumGlue V a (V.finHeisenbergOp (y i) V.vacElem) := by
    rw [hf, Fintype.sum_prod_type, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [vacuumGlue_apply]
    apply Finset.sum_congr rfl
    intro g _
    rw [finHeisenbergOp_finHeisenbergOp, hdisj]
    simp
  have hden (i) : star 𝔪.generator.val • (u + y i) ∈ stdLattice E J := by
    rw [smul_add]
    exact add_mem hu (hy i)
  choose t μ hμ he using fun i ↦ residue_vacuum_phase 𝔪 V z hz (hden i)
  let ψ := fun i ↦ selfDualAddChar E (star traceOneAdele * star (y i) ⬝ᵥ u)
  refine Or.inr ⟨t, fun i ↦ ξ * (ψ i * μ i),
    fun i ↦ hξ.mul ((isOfFinOrder_ψf _).mul (hμ i)), ?_⟩
  rw [hmove, hfy, map_smul, map_smul, smul_comm ξ c, map_sum, map_sum, Finset.smul_sum (r := ξ)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [vacuumGlue_comm V a u hou, finHeisenbergOp_finHeisenbergOp, he]
  simp only [map_smul, v, ψ, mul_smul]

end Colmez.Seesaw
