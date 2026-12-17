import ColmezArithmetic.SeesawFourier
import Colmez.SeesawCoefficients

/-!
# The denominator of an evaluated pair

Compose two moved Fourier expansions with a bilinear evaluation on
vacuum translates. The scalar of that evaluation is carried through
without entering the coefficient bound. The two edge denominators and
the order bound for the remaining quotient cost at most the fourth
power of the maximal residue matrix size.
-/

noncomputable section

open New New.Space New.Grading New.Seesaw New.WeilData NumberField Fintype Finset

namespace Colmez.Seesaw

section Combine

variable {I T : Type*} [Fintype I] [Fintype T] {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- Substituting a finite expansion into a second one multiplies
denominators and preserves the bound one on total absolute value. -/
theorem combine_translates {B r s : ℕ} (a : I → ℂ) {x : I → D} (v : T → D) (c : ℂ)
    (ha : ∀ i, IsIntegral ℤ ((B : ℂ)^r * a i))
    (hma : ∀ σ : ℂ →+* ℂ, ∑ i, ‖σ (a i)‖ ≤ 1)
    (hx : ∀ i, ∃ p : T → ℂ, (∀ t, IsIntegral ℤ ((B : ℂ)^s * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧ x i = c • ∑ t, p t • v t) :
    ∃ q : T → ℂ, (∀ t, IsIntegral ℤ ((B : ℂ)^(r+s) * q t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (q t)‖ ≤ 1) ∧
        (∑ i, a i • x i) = c • ∑ t, q t • v t := by
  choose p hi hm he using hx
  refine ⟨fun t ↦ ∑ i, a i * p i t, ?_, ?_, ?_⟩
  · intro t
    rw [pow_add, mul_sum, ← mem_integralClosure_iff]
    apply (integralClosure ℤ ℂ).sum_mem
    intro i _
    rw [mul_mul_mul_comm]
    exact (ha i).mul (hi i t)
  · intro σ
    simp only [map_sum, map_mul]
    calc
      _ ≤ ∑ t, ∑ i, ‖σ (a i) * σ (p i t)‖ := sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ i, ‖σ (a i)‖ * ∑ t, ‖σ (p i t)‖ := by
        rw [sum_comm]
        simp only [norm_mul, mul_sum]
      _ ≤ ∑ i, ‖σ (a i)‖ :=
        sum_le_sum fun i _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hm i σ)
      _ ≤ _ := hma σ
  · calc
      _ = ∑ i, c • (∑ t, (a i * p i t) • v t) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he, smul_comm (a i) c, Finset.smul_sum]
        simp only [smul_smul]
      _ = _ := by
        rw [← Finset.smul_sum]
        simp only [Finset.sum_smul]
        rw [sum_comm]

/-- The four rectangular matrix spaces all have at most `n^2` entries.
This is the exponent comparison before gluing at the auxiliary prime. -/
theorem pair_degree_cost {d₀ d₁ d₂ n₀ n₁ n₂ n : ℕ}
    (h₀ : d₀ ≤ n) (h₁ : d₁ ≤ n) (h₂ : d₂ ≤ n)
    (g₀ : n₀ ≤ n) (g₁ : n₁ ≤ n) (g₂ : n₂ ≤ n) :
    d₁*d₀ + (d₂*d₁ + (n₀+n₂)*n₁) ≤ n^2 * 4 := by
  rw [add_mul, sq]
  have := Nat.mul_le_mul h₁ h₀
  have := Nat.mul_le_mul h₂ h₁
  have := Nat.mul_le_mul g₀ g₁
  have := Nat.mul_le_mul g₂ g₁
  omega

/-- The amount left after evaluation is an integral power of the
residue cardinality. It is independent of the translation. -/
theorem enlarge_denominator {B r s : ℕ} (h : r ≤ s) {z : ℂ}
    (hz : IsIntegral ℤ ((B : ℂ)^r * z)) : IsIntegral ℤ ((B : ℂ)^s * z) := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) B).pow _).mul hz

end Combine

variable {E ι₀ ι₁ ι₂ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ε₀ : ι₀ → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ}
    {e₀ e₁ e₂ : InfinitePlace E → ℤ}
    {ψ₀ ψ₁ ψ₂ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {a₀ a₁ a₂ : AutChar E}
    (𝔪 : Modulus E) (V₀ : Space E ι₀ ε₀) (V₁ : Space E ι₁ ε₁) (V₂ : Space E ι₂ ε₂)
    {D T : Type*} [AddCommGroup D] [Module ℂ D] [Fintype T]

/-- A local calculation on pairs of translated vacua suffices for every
pair of moved matrix indicators. The translation family and the scalar
are the same for every choice of the three compact points. -/
theorem moved_pair_expansion
    (ha₀ : a₀.HasWeight e₀ ψ₀) (ha₁ : a₁.HasWeight e₁ ψ₁) (ha₂ : a₂.HasWeight e₂ ψ₂)
    (z : (ι₁ × ι₀ → 𝔪.ResidueRing) → ι₁ × ι₀ → Ô E) (hz : ∀ d, 𝔪.reduction ∘ z d = d)
    (w : (ι₂ × ι₁ → 𝔪.ResidueRing) → ι₂ × ι₁ → Ô E) (hw : ∀ d, 𝔪.reduction ∘ w d = d)
    {n₀ n₁ n₂ n : ℕ} (h₀ : Fintype.card ι₀ ≤ n) (h₁ : Fintype.card ι₁ ≤ n)
    (h₂ : Fintype.card ι₂ ≤ n) (g₀ : n₀ ≤ n) (g₁ : n₁ ≤ n) (g₂ : n₂ ≤ n)
    (L : 𝒮 (V₀.hom V₁) →ₗ[ℂ] 𝒮 (V₁.hom V₂) →ₗ[ℂ] D) (v : T → D) (c : ℂ)
    (heval : ∀ i j, ∃ p : T → ℂ,
      (∀ t, IsIntegral ℤ ((Fintype.card 𝔪.ResidueRing : ℂ)^((n₀+n₂)*n₁) * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧
      L ((V₀.hom V₁).finHeisenbergOp (residueDisplacement 𝔪 (z i)) (V₀.hom V₁).vacElem)
        ((V₁.hom V₂).finHeisenbergOp (residueDisplacement 𝔪 (w j)) (V₁.hom V₂).vacElem) =
          c • ∑ t, p t • v t)
    (A : Matrix ι₁ ι₀ 𝔪.ResidueRing) (B : Matrix ι₂ ι₁ 𝔪.ResidueRing)
    (k₀ : stdLevel E ι₀) (k₁ : stdLevel E ι₁) (k₂ : stdLevel E ι₂) :
    ∃ q : T → ℂ, (∀ t, IsIntegral ℤ (((Fintype.card 𝔪.ResidueRing ^ (n^2) : ℕ) : ℂ)^4 * q t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (q t)‖ ≤ 1) ∧
      L (pairWeil V₀ V₁ a₀ a₁ ((1, k₀.val), 1, k₁.val)
          (vacuumDatum V₀ V₁ 𝔪 (Pi.single A 1)).val)
        (pairWeil V₁ V₂ a₁ a₂ ((1, k₁.val), 1, k₂.val)
          (vacuumDatum V₁ V₂ 𝔪 (Pi.single B 1)).val) =
        c • ∑ t, q t • v t := by
  obtain ⟨a, ha, hma, ea⟩ := moved_indicator_expansion 𝔪 V₀ V₁ ha₀ ha₁ z hz A k₀ k₁
  obtain ⟨b, hb, hmb, eb⟩ := moved_indicator_expansion 𝔪 V₁ V₂ ha₁ ha₂ w hw B k₁ k₂
  let x := fun i ↦ (V₀.hom V₁).finHeisenbergOp
    (residueDisplacement 𝔪 (z i)) (V₀.hom V₁).vacElem
  let y := fun j ↦ (V₁.hom V₂).finHeisenbergOp
    (residueDisplacement 𝔪 (w j)) (V₁.hom V₂).vacElem
  have hxy (i) := combine_translates (x := fun j ↦ L (x i) (y j))
    b v c hb (fun σ ↦ (hmb σ).le) (heval i)
  obtain ⟨q, hq, hm, he⟩ := combine_translates (x := fun i ↦ ∑ j, b j • L (x i) (y j))
    a v c ha (fun σ ↦ (hma σ).le) hxy
  refine ⟨q, ?_, hm, ?_⟩
  · intro t
    rw [Nat.cast_pow, ← pow_mul]
    exact enlarge_denominator (pair_degree_cost h₀ h₁ h₂ g₀ g₁ g₂) (hq t)
  rw [ea, eb, ← he]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, x, y]
  rw [sum_comm]
  simp only [mul_comm]

end Colmez.Seesaw
