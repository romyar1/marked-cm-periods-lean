import ColmezArithmetic.SeesawLevels
import Lib.ClassField.HeckeCharacter.Basic
import Lib.Weil.Seesaw

/-!
# Coefficients of a moved residue indicator

For integral outer points the residue indicator is moved to another
indicator, times a root of unity. Fourier inversion then gives a family
of translates independent of the outer points. Their coefficients have
total absolute value one after any complex ring embedding. The exact
order of the residue matrix space clears all denominators.
-/

noncomputable section

open New New.Space New.Grading New.Seesaw New.WeilData New.stdLattice
open NumberField Matrix Fintype

namespace Colmez.Seesaw

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {e e' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {a b : AutChar E}

/-- A compact determinant contributes a root of unity, even when the
infinite weight of the automorphic character is nonzero. -/
theorem finite_order_det (ha : a.HasWeight e ψ) (k : stdLevel E ι) :
    IsOfFinOrder (a.val (detFin ε k.val) : ℂ) := by
  classical
  let S := ha.finite_ramification.toFinset
  have hS : ∀ w ∉ S, ψ w = 1 := by simp +contextual [S]
  have hk : (detFin ε k.val : 𝔸 E).snd ∈ Ô E := by simp [IsIntMatrix.det_mem (mem_stdLevel.mp k.2)]
  rw [ha.apply_eq _ hk, finprod_tame_eq_prod_reduceU1 _ hS hk]
  have harch : (∏ v : InfinitePlace E, (detFin ε k.val : 𝔸 E).fst v ^ e v) = 1 := by simp
  rw [harch, one_mul]
  clear hS
  generalize S = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert w T hw ih =>
    rw [Finset.prod_insert hw]
    let r := reduceU1 w ⟨detFin ε k.val, mem_integralU1_empty_of_snd_mem_Ô hk⟩
    have ht := (Units.coeHom (ResField w)).isOfFinOrder (isOfFinOrder_of_finite r)
    exact ((ψ w).toMonoidHom.isOfFinOrder ht).mul ih

/-- Clearing a normalized list of phases needs exactly the cardinality
of its index type. Repetitions in the list are harmless. -/
theorem phase_average {I : Type} [Fintype I] [Nonempty I] (ζ : I → ℂ)
    (hζ : ∀ i, IsOfFinOrder (ζ i)) :
    let r := fun i ↦ (card I : ℂ)⁻¹ * ζ i
    (∀ i, IsIntegral ℤ ((card I : ℂ) * r i)) ∧
    ∀ σ : ℂ →+* ℂ, ∑ i, ‖σ (r i)‖ = 1 := by
  intro r
  have hn : (card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
  constructor
  · intro i
    obtain ⟨m, hm, h⟩ := (hζ i).exists_pow_eq_one
    apply IsIntegral.of_pow hm
    rw [show (card I : ℂ) * r i = ζ i from mul_inv_cancel_left₀ hn _, h]
    exact isIntegral_one
  · intro σ
    have hnorm (i : I) : ‖σ (ζ i)‖ = 1 := (σ.toMonoidHom.isOfFinOrder (hζ i)).norm_eq_one
    simp [r, hnorm, card_ne_zero]

variable [WeilData E] (𝔪 : Modulus E)

/-- The frequencies used in Fourier inversion for a residue function.
Only the chosen lifts of the finite residue vectors occur here. -/
def residueDisplacement (z : ι → Ô E) : ι → 𝔸f E :=
  star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ z)

omit [Fintype ι] [DecidableEq ι] [WeilData E] in
/-- The conjugate generator clears all finite coordinates. -/
theorem displacement_integral (z : ι → Ô E) :
    star 𝔪.generator.val • residueDisplacement 𝔪 z ∈ stdLattice E ι := by
  intro i
  have hmul : 𝔪.generator.val * (idem 𝔪.places * (𝔪.generator⁻¹.val * (z i : 𝔸f E))) =
      idem 𝔪.places * (z i : 𝔸f E) := by
    rw [mul_left_comm, ← mul_assoc 𝔪.generator.val, Units.mul_inv, one_mul]
  change star 𝔪.generator.val * star (idem 𝔪.places * (𝔪.generator⁻¹.val * (z i : 𝔸f E))) ∈ Ô E
  rw [← star_mul', hmul]
  exact star_mem_Ô (mul_mem (idem_mem_Ô _) (z i).2)

variable (V : Space E ι ε) (V' : Space E ι' ε')

/-- A compact pair moves the indicator to a single new point and
multiplies it by a phase of finite order. -/
theorem moved_indicator (ha : a.HasWeight e ψ) (hb : b.HasWeight e' ψ')
    (A : Matrix ι' ι 𝔪.ResidueRing) (k : stdLevel E ι) (k' : stdLevel E ι') :
    ∃ B : Matrix ι' ι 𝔪.ResidueRing, ∃ u : ℂ, IsOfFinOrder u ∧
      pairWeil V V' a b ((1, k.val), 1, k'.val) (vacuumDatum V V' 𝔪 (Pi.single A 1)).val =
        u • (vacuumDatum V V' 𝔪 (Pi.single B 1)).val := by
  let B := (𝔪.reductionGL k').val * A * (𝔪.reductionGL k)⁻¹.val
  have hAB : A = (𝔪.reductionGL k')⁻¹.val * B * (𝔪.reductionGL k).val := by
    simp [B, Matrix.mul_assoc]
  let u := pairChar a b (((1, k.val), (1, k'.val)) : G E ε × G E ε')
  have hu : IsOfFinOrder u := by
    unfold u
    rw [pairChar_apply]
    exact (finite_order_det (ε := ε') ha k').mul
      (invMonoidHom.isOfFinOrder (finite_order_det (ε := ε) hb k))
  have hmove : pairWeil V V' a b ((1, k.val), 1, k'.val)
      (vacuumDatum V V' 𝔪 (Pi.single A 1)).val =
        u • (vacuumDatum V V' 𝔪 (Pi.single B 1)).val := by
    have hv (C : Matrix ι' ι 𝔪.ResidueRing) :
        modDatum V V' 𝔪 (Pi.single C 1) Fock.vacVector =
          (vacuumDatum V V' 𝔪 (Pi.single C 1)).val :=
      projReal_eq_self_of_mem_finitePart (vacuumDatum V V' 𝔪 (Pi.single C 1)).property
    rw [← hv, ← hv]
    exact Exchange.pairWeil_modDatum_single (S := V) (T := V') (𝔪 := 𝔪) (a := a) (b := b) (v := Fock.vacVector) k k' hAB
  exact ⟨B, u, hu, hmove⟩

/-- Fourier inversion with a fixed common phase. -/
theorem scaled_residue_expansion (u : ℂ) (hu : IsOfFinOrder u) (A : ι → 𝔪.ResidueRing)
    (z : (ι → 𝔪.ResidueRing) → ι → Ô E) (hz : ∀ d, 𝔪.reduction ∘ z d = d) :
    ∃ c : (ι → 𝔪.ResidueRing) → ℂ,
      (∀ d, IsIntegral ℤ ((card (ι → 𝔪.ResidueRing) : ℂ) * c d)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ d, ‖σ (c d)‖ = 1) ∧
      u • V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single A 1)) V.vacElem =
        ∑ d, c d • V.finHeisenbergOp (residueDisplacement 𝔪 (z d)) V.vacElem := by
  let ζ := fun d : ι → 𝔪.ResidueRing ↦ u * 𝔪.primAddChar (-A ⬝ᵥ d)
  have hroot (c : 𝔪.ResidueRing) : IsOfFinOrder (𝔪.primAddChar c) := by
    obtain ⟨x, rfl⟩ := 𝔪.reduction_surjective c
    rw [Modulus.primAddChar_reduction, selfDualAddChar_apply]
    exact isOfFinOrder_ψf _
  have hζ (d) : IsOfFinOrder (ζ d) := hu.mul (hroot _)
  obtain ⟨hint, hmass⟩ := phase_average ζ hζ
  refine ⟨fun d ↦ (card (ι → 𝔪.ResidueRing) : ℂ)⁻¹ * ζ d, hint, hmass, ?_⟩
  rw [𝔪.schrodingerOp_single_eq_mean_translate_projOn V _ _ hz, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [V.projOn_vacElem]
  simp only [ζ, residueDisplacement, smul_smul, mul_left_comm]

/-- Uniform translated-vacuum expansion for the moved point datum of a
single arrow. The index `d` runs over the residue matrix entries. -/
theorem moved_indicator_expansion (ha : a.HasWeight e ψ) (hb : b.HasWeight e' ψ')
    (z : (ι' × ι → 𝔪.ResidueRing) → ι' × ι → Ô E) (hz : ∀ d, 𝔪.reduction ∘ z d = d)
    (A : Matrix ι' ι 𝔪.ResidueRing) (k : stdLevel E ι) (k' : stdLevel E ι') :
    ∃ c : (ι' × ι → 𝔪.ResidueRing) → ℂ,
      (∀ d, IsIntegral ℤ ((card 𝔪.ResidueRing : ℂ) ^ (card ι' * card ι) * c d)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ d, ‖σ (c d)‖ = 1) ∧
      pairWeil V V' a b ((1, k.val), 1, k'.val) (vacuumDatum V V' 𝔪 (Pi.single A 1)).val =
        ∑ d, c d • (V.hom V').finHeisenbergOp (residueDisplacement 𝔪 (z d)) (V.hom V').vacElem := by
  obtain ⟨B, u, hu, hmove⟩ := moved_indicator 𝔪 V V' ha hb A k k'
  have hvec : (Pi.single B 1 : Matrix ι' ι 𝔪.ResidueRing → ℂ) ∘ vecToMatrix =
      Pi.single (matrixToVec B) 1 := by
    funext d
    have he : vecToMatrix d = B ↔ d = matrixToVec B :=
      ⟨fun h ↦ by rw [← h, matrixToVec_vecToMatrix], fun h ↦ by rw [h, vecToMatrix_matrixToVec]⟩
    simp [Pi.single_apply, he]
  obtain ⟨c, hc, hmass, hsum⟩ := scaled_residue_expansion 𝔪 (V.hom V') u hu (matrixToVec B) z hz
  refine ⟨c, ?_, hmass, ?_⟩
  · simpa only [card_fun, card_prod, Nat.cast_pow] using hc
  rw [hmove]
  rw [← hvec] at hsum
  exact hsum


omit [Fintype ι] [DecidableEq ι] [WeilData E] in
/-- No new supporting prime occurs in the Fourier expansion. -/
theorem displacement_zero_off (z : ι → Ô E) (i : ι) (w : FinPlace E) (hw : star w ∉ 𝔪.places) :
    residueDisplacement 𝔪 z i w = 0 := by
  simp [residueDisplacement, star_idem, hw]

end Colmez.Seesaw
