import ColmezArithmetic.SeesawGluing

/-!
# Auxiliary denominators on both sides of a joined pair

A change of additive coordinates carries the mixed denominators to
the same conjugate denominator on every coordinate. The phase and
the subgroup count are taken before adding the terminal shifts.
-/
noncomputable section
open New New.Space New.stdLattice New.WeilData NumberField Matrix Fintype
open scoped Classical
namespace Colmez.Seesaw

variable {E J : Type} [Field E] [CMType E] (𝔪 : Modulus E)

structure Orientation (J : Type) where
  weight : J → 𝔸f E
  coord : (J → 𝔸f E) ≃+ (J → 𝔸f E)
  integral : ∀ x, coord x ∈ stdLattice E J ↔ x ∈ stdLattice E J
  clears : ∀ x, (∀ i, weight i * x i ∈ Ô E) →
    star 𝔪.generator.val • coord x ∈ stdLattice E J

namespace Orientation
variable {𝔪} (O : Orientation 𝔪 J)
    (z : (J → 𝔪.ResidueRing) → J → Ô E) (hz : ∀ d, 𝔪.reduction ∘ z d = d)

def shift (d : J → 𝔪.ResidueRing) := O.coord.symm (residueDisplacement 𝔪 (z d))

include hz in
theorem representative {x : J → 𝔸f E} (hx : ∀ i, O.weight i * x i ∈ Ô E) :
    ∃ d, x - O.shift z d ∈ stdLattice E J := by
  obtain ⟨d,hd⟩ := residue_representative 𝔪 z hz (O.clears x hx)
  exact ⟨d,(O.integral _).mp (by rw [map_sub,shift,AddEquiv.apply_symm_apply]; exact hd)⟩

variable [Fintype J] {Q : Type} [Fintype Q] [AddCommGroup Q]

theorem card_dvd (y : Q → J → 𝔸f E) (hy : ∀ i j, O.weight j * y i j ∈ Ô E)
    (ha : ∀ i k, y (i+k) - (y i + y k) ∈ stdLattice E J)
    (hi : ∀ i k, y i - y k ∈ stdLattice E J → i = k) :
    card Q ∣ card 𝔪.ResidueRing ^ card J := by
  refine conjugate_quotient_card 𝔪 (fun i ↦ O.coord (y i)) (fun i ↦ O.clears _ (hy i)) ?_ ?_
  · intro i k
    simpa only [map_sub,map_add] using (O.integral _).mpr (ha i k)
  · intro i k h
    exact hi i k ((O.integral _).mp (by rw [map_sub]; exact h))

variable [DecidableEq J] [WeilData E] {ε : J → ℤˣ} (V : Space E J ε)

include hz in
theorem vacuum_phase {x : J → 𝔸f E} (hx : ∀ i, O.weight i * x i ∈ Ô E) :
    ∃ d, ∃ ξ : ℂ, IsOfFinOrder ξ ∧ V.finHeisenbergOp x V.vacElem =
      ξ • V.finHeisenbergOp (O.shift z d) V.vacElem := by
  obtain ⟨d,hd⟩ := O.representative z hz hx
  let y := O.shift z d
  let ξ := selfDualAddChar E (star traceOneAdele * star (x - y) ⬝ᵥ y)
  have hξ : IsOfFinOrder ξ := isOfFinOrder_ψf _
  have hne : ξ ≠ 0 := by
    intro heq
    have hn := hξ.norm_eq_one
    simp [heq] at hn
  have he := V.finHeisenbergOp_finHeisenbergOp y (x - y) V.vacElem
  rw [V.finHeisenbergOp_vacElem hd, show y + (x - y) = x by abel] at he
  refine ⟨d, ξ⁻¹, invMonoidHom.isOfFinOrder hξ, ?_⟩
  change V.finHeisenbergOp x V.vacElem = ξ⁻¹ • V.finHeisenbergOp y V.vacElem
  rw [he]
  exact (inv_smul_smul₀ hne _).symm

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {G : Type} [Fintype G]

include hz in
theorem projection_cost
    (a : G → J → 𝔸f E) (y : Q → J → 𝔸f E)
    (hy : ∀ i j, O.weight j * y i j ∈ Ô E)
    (ha : ∀ i k, y (i+k) - (y i + y k) ∈ stdLattice E J)
    (hi : ∀ i k, y i - y k ∈ stdLattice E J → i = k)
    (hdisj : ∀ i g, star (y i) ⬝ᵥ a g = 0)
    (c : ℂ) (f : 𝒮 V)
    (hf : f = c • ∑ r : G × Q, V.finHeisenbergOp (a r.1 + y r.2) V.vacElem)
    (L : 𝒮 V →ₗ[ℂ] D) (x : D)
    (hx : x = 0 ∨ ∃ (ξ : ℂ) (u : J → 𝔸f E), IsOfFinOrder ξ ∧
      (∀ j, O.weight j * u j ∈ Ô E) ∧ (∀ g, star (a g) ⬝ᵥ u = 0) ∧
      x = ξ • L (V.finHeisenbergOp u f)) :
    ∃ p : (J → 𝔪.ResidueRing) → ℂ,
      (∀ t, IsIntegral ℤ ((card 𝔪.ResidueRing : ℂ)^card J * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧
      x = (c * (card Q : ℂ)) • ∑ t, p t • L (vacuumGlue V a
        (V.finHeisenbergOp (O.shift z t) V.vacElem)) := by
  let v := fun t ↦ L (vacuumGlue V a
    (V.finHeisenbergOp (O.shift z t) V.vacElem))
  simp only [← Nat.cast_pow]
  apply quotient_phase_sum (O.card_dvd y hy ha hi) v c x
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
  have hden (i : Q) (j : J) : O.weight j * (u + y i) j ∈ Ô E := by
    rw [Pi.add_apply,mul_add]
    exact add_mem (hu j) (hy i j)
  choose t μ hμ he using fun i ↦ O.vacuum_phase z hz V (hden i)
  let ψ := fun i ↦ selfDualAddChar E (star traceOneAdele * star (y i) ⬝ᵥ u)
  refine Or.inr ⟨t, fun i ↦ ξ * (ψ i * μ i),
    fun i ↦ hξ.mul ((isOfFinOrder_ψf _).mul (hμ i)), ?_⟩
  rw [hmove, hfy, map_smul, map_smul, smul_comm ξ c, map_sum, map_sum, Finset.smul_sum (r := ξ)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [vacuumGlue_comm V a u hou, finHeisenbergOp_finHeisenbergOp, he]
  simp only [map_smul, v, ψ, mul_smul]

end Orientation
end Colmez.Seesaw
