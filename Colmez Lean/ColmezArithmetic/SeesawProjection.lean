import Lib.Weil.Construction.VacuumProjections
import Lib.Weil.MixedModel.ZeroTerm
import Lib.Weil.Periods.PointLattice

/-!
# Finite support of an adelic zero term

The character test is applied directly to the adelic zero term with a
real vector already inserted. No choice of an adapted real frame or
factorization of the zero-term map is needed. We separate the adelic
argument from the extension of an integral character on a subspace.
The lattice argument is motivated by Axiom Math's
`New.UpperBound.Seesaw.EdgePairEvaluation`.
-/

noncomputable section

open New New.Space New.Space.Splitting New.stdLattice Matrix Prod

namespace Colmez.Seesaw

variable {E n p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [WeilData E]

/-- A character on the columns of a finite adelic injection extends
integrally if it is trivial on the preimage of the standard lattice. -/
theorem integral_character_extension {A : Matrix n p (𝔸f E)} (hA : HasLeftInv A)
    (z : p → 𝔸f E) (hz : ∀ u, A *ᵥ u ∈ stdLattice E n →
      selfDualAddChar E (star u ⬝ᵥ z) = 1) :
    ∃ l ∈ stdLattice E n, Aᴴ *ᵥ l = z := by
  obtain ⟨b, _, hb, B, hB, hBA⟩ := isValuationPair_Ô.exists_isPrimitiveMatrix_mul hA
  have hint : b.valᴴ *ᵥ z ∈ stdLattice E p := by
    apply mem_stdLattice_iff_selfDualAddChar.mpr
    intro u hu
    have hm : A *ᵥ (b.val *ᵥ u) ∈ stdLattice E n := by
      rw [mulVec_mulVec]
      exact hb.mulVec hu
    simpa only [star_mulVec, ← dotProduct_mulVec] using hz _ hm
  refine ⟨Bᴴ *ᵥ b.valᴴ *ᵥ z, hB.conjTranspose.mulVec hint, ?_⟩
  have hleft : b.valᴴ * (Aᴴ * Bᴴ) = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hBA
  apply mulVec_injective_of_isUnit b.isUnit.star
  rw [star_eq_conjTranspose, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc b.valᴴ Aᴴ Bᴴ, hleft, Matrix.one_mul]

variable {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {ε : n → ℤˣ} {ε₀ : n₀ → ℤˣ}
    {V : Space E n ε} {V₀ : Space E n₀ ε₀} (D : V.Splitting V₀ p)

/-- Translations along the finite isotropic frame disappear after
taking the full zero term, even with an arbitrary real datum. -/
theorem integral_zeroTerm_frame
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E ε)))
    (b : p → 𝔸f E) (f : 𝒮 V) :
    D.zeroTerm (V.integrated v (V.finHeisenbergOp (D.kAdelic.map snd *ᵥ b) f)) =
      D.zeroTerm (V.integrated v f) := by
  have hdual : (D.kAdelic.map snd)ᴴ = D.lCoord.map snd := Matrix.ext (by simp [lCoord, stdForm])
  have hgram : (D.kAdelic.map snd)ᴴ * D.kAdelic.map snd = 0 := by
    rw [hdual, ← RingHom.coe_snd, ← Matrix.map_mul, D.lCoord_mul_kAdelic]
    rfl
  have hzero : star (D.kAdelic.map snd *ᵥ b) ⬝ᵥ (D.kAdelic.map snd *ᵥ b) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hgram, zero_mulVec, dotProduct_zero]
  rw [integrated_finHeisenbergOp, finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero _ hzero,
    ← mulVec_finVec, D.zeroTerm_rho_kAdelic]

/-- At a nonzero zero term the finite displacement is in the dual
period lattice modulo the orthogonal complement of the isotropic frame. -/
theorem integral_zeroTerm_support
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E ε)))
    (M M' : Matrix n n (𝔸f E)) (hM : M * M'ᴴ = 1)
    {f : 𝒮 V} (hf : ∀ x ∈ stdLattice E n, V.finHeisenbergOp (M *ᵥ x) f = f)
    {z : n → 𝔸f E} (h : D.zeroTerm (V.integrated v (V.finHeisenbergOp z f)) ≠ 0) :
    ∃ l ∈ stdLattice E n, (D.kAdelic.map snd)ᴴ *ᵥ (z - M' *ᵥ l) = 0 := by
  let K := D.kAdelic.map snd
  have hinv : HasLeftInv (M'ᴴ * K) := by
    refine ⟨D.kCoord.map snd * M, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hM, Matrix.one_mul]
    simp [K, ← RingHom.coe_snd, ← Matrix.map_mul]
  have hχ (u : p → 𝔸f E) (hu : (M'ᴴ * K) *ᵥ u ∈ stdLattice E n) :
      selfDualAddChar E (star u ⬝ᵥ (Kᴴ *ᵥ z)) = 1 := by
    have hp : V.finHeisenbergOp (K *ᵥ u) f = f := by
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hM, Matrix.one_mul] using hf _ hu
    have hc := congrArg (fun w ↦ D.zeroTerm (V.integrated v w))
      (V.finHeisenbergOp_comm z (K *ᵥ u) f)
    rw [hp] at hc
    rw [map_smul, map_smul, integral_zeroTerm_frame D, star_mulVec, ← dotProduct_mulVec] at hc
    exact smul_left_injective ℂ h (hc.symm.trans (one_smul ℂ _).symm)
  obtain ⟨l, hl, he⟩ := integral_character_extension hinv (Kᴴ *ᵥ z) hχ
  refine ⟨l, hl, ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec] at he
  exact (mulVec_sub Kᴴ z (M' *ᵥ l)).trans (sub_eq_zero.mpr he.symm)

end Colmez.Seesaw
