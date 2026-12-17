import ColmezArithmetic.SeesawFrequency
import Lib.Weil.DualPair.Defs
import Lib.Weil.DualPair.KernelLaws

/-!
# Heisenberg periods and compact support for residue data

Fourier inversion gives the periods of any residue function applied to
the vacuum. This includes the inclusion-matrix indicator of the lower
chain. The argument does not use a bound for its coefficients. The
result supplies the frequency hypothesis and the compact-support
conclusion of the lattice induction.
-/

noncomputable section

open New New.Seesaw New.Space New.Grading New.WeilData New.stdLattice Matrix Valued

namespace Colmez.Seesaw

variable {E ι : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (V : Space E ι ε)

/-- Integral translations at the given period commute with every dual
lattice translate of the vacuum. -/
theorem fixed_dual_translate {u : 𝔸f E} (hu : u ∈ Ô E) {x t : ι → 𝔸f E}
    (hx : x ∈ stdLattice E ι) (ht : star u • t ∈ stdLattice E ι) :
    V.finHeisenbergOp (u • x) (V.finHeisenbergOp t V.vacElem) =
      V.finHeisenbergOp t V.vacElem := by
  have hc : selfDualAddChar E (star t ⬝ᵥ (u • x)) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star u • t) ht
  rw [finHeisenbergOp_comm, hc, one_smul, finHeisenbergOp_vacElem (smul_mem_stdLattice hu hx)]

/-- Every function of the reduction has the generator as a Heisenberg
period. The same argument applies to arbitrary complex coefficients. -/
theorem fixed_residue_vacuum (𝔪 : Modulus E) (Ψ : (ι → 𝔪.ResidueRing) → ℂ)
    {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) :
    V.finHeisenbergOp (𝔪.generator.val • x) (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) V.vacElem) =
      V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) V.vacElem := by
  obtain ⟨z, hz⟩ : ∃ z : (ι → 𝔪.ResidueRing) → ι → Ô E, ∀ b, 𝔪.reduction ∘ z b = b :=
    𝔪.reduction_surjective.comp_left.hasRightInverse
  have hdual (b : ι → 𝔪.ResidueRing) :
      star 𝔪.generator.val • star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ z b) ∈
        stdLattice E ι := by
    intro i
    have hmul : 𝔪.generator.val * (idem 𝔪.places *
        (𝔪.generator⁻¹.val * (z b i : 𝔸f E))) = idem 𝔪.places * (z b i : 𝔸f E) := by
      rw [mul_left_comm, ← mul_assoc 𝔪.generator.val, Units.mul_inv, one_mul]
    change star 𝔪.generator.val * star (idem 𝔪.places *
      (𝔪.generator⁻¹.val * (z b i : 𝔸f E))) ∈ Ô E
    rw [← star_mul', hmul]
    exact star_mem_Ô (mul_mem (idem_mem_Ô _) (z b i).2)
  have hs (a : ι → 𝔪.ResidueRing) :
      V.finHeisenbergOp (𝔪.generator.val • x)
          (V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) V.vacElem) =
        V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) V.vacElem := by
    rw [𝔪.schrodingerOp_single_eq_mean_translate_projOn V _ a hz, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [V.projOn_vacElem, map_smul, map_smul, fixed_dual_translate V 𝔪.generator_mem hx (hdual b)]
  rw [pi_eq_sum_univ' Ψ]
  simp [hs]

variable (R : AnalyticRow E) (𝔪 : Modulus E)

/-- The finite datum is a residue function on the matrix space at each
step up to the end of the supporting row. -/
def AnalyticRow.ResidueData : Prop :=
  ∀ k, k+1 ≤ R.len → ∃ v, ∃ (Ψ : Matrix (R.Y (k+1)) (R.Y k) 𝔪.ResidueRing → ℂ),
    R.datum k = ((R.space k).hom (R.space (k+1))).integrated v
      (vacuumDatum (R.space k) (R.space (k+1)) 𝔪 Ψ).val

/-- The frequency inclusion for residue data now needs only the idele
identity specifying the modulus in the chosen frames. -/
theorem frequency_of_residues {a : (𝔸f E)ˣ} (ha : a⁻¹ = star 𝔪.generator / α)
    (hd : R.ResidueData 𝔪) : R.FrequencyBound a := by
  apply frequency_of_periods R ha
  intro k hk
  obtain ⟨v, Ψ, he⟩ := hd k hk
  exact ⟨v, _, he, fun _ hx ↦ fixed_residue_vacuum _ 𝔪 (Ψ ∘ vecToMatrix) hx⟩

/-- The support induction for the residue row. The frequency and
Heisenberg inputs have both been discharged. -/
theorem bounded_of_residues {P : Finset (FinPlace E)} {a π β : (𝔸f E)ˣ}
    (ha : a⁻¹ = star 𝔪.generator / α) (hd : R.ResidueData 𝔪)
    (hπ : IsSplitSquarefree P R.N π)
    (hspan : ∀ k (hk : k ≤ R.len), (R.grading k hk).SpansLattice a π
      (divStar a ^ ((R.len-k+2) / 2)) β)
    (hv : ∀ k (hk : k ≤ R.len) (w : FinPlace E),
      v (algebraMap E (𝔸f E) (R.grading k hk).genericConst.val w) =
        v ((β⁻¹.val * (a.val * star a.val)) w))
    (hs : R.VanishesAtSplit P) : R.Bounded :=
  bounded_of_frequency R hπ hspan hv (frequency_of_residues R 𝔪 ha hd) hs

/-- A nonzero intermediate period has finite argument in the product
of the Bessel group and the full standard compact. -/
theorem support_in_compact (hb : R.Bounded)
    (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))
    (hy : y 0 ∈ stdLevel E (R.Y 0)) (k : ℕ) (hk : k+1 ≤ R.len)
    (g : G E (R.signs (k+1)))
    (hg : R.unfoldStage ξ y k (by omega) (R.grading (k+1) hk) g ≠ 0) :
    ∃ r : (R.grading (k+1) hk).besselFin,
      (r : Gf E (R.Y (k+1)))⁻¹ * g.2 ∈ stdLevel E (R.Y (k+1)) :=
  compact_of_bounded _ (q := 1) (by simp) (hb ξ y hy k hk g hg)

end Colmez.Seesaw
