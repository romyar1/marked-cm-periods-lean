import ColmezArithmetic.ArchGeometry
import ColmezArithmetic.ArchSource

/-!
# The evaluated class expansion in the Weyl tensor norm

The Hilbert space in `Arch.Expansion` is now the orthonormal tensor
space of Axiom Math. We deduce the stack count from the dimension
bound on the actual level forms and the last step from the integral
restriction. This leaves the class-sum identity, its absolute coefficient
bound, the short input and the consecutive Schur estimates.
-/

noncomputable section
namespace Colmez.Arch

open New New.GL NumberField Fintype Finset Real Matrix Module
open scoped Matrix ComplexOrder

section Tensor

variable {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {κ : I → ℕ → ℕ}

/-- The integral filling matrix realizes the Weyl module in the
orthonormal tensor basis. -/
def tensorMap (n : Type) [Fintype n] [DecidableEq n] (κ : I → ℕ → ℕ) :
    (WeylIndex n κ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (ColumnFilling (fun _ : I => n) κ) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (fillingMatrixOver ℂ (fun _ : I => n) κ).mulVecLin

theorem tensor_norm_sq (x : WeylIndex n κ → ℂ) : ‖tensorMap n κ x‖ ^ 2 = weylNormSq x := by
  let F := fillingMatrixOver ℂ (fun _ : I => n) κ
  have he : Fᵀ = Fᴴ := by ext; simp [F]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  change (star (F *ᵥ x) ⬝ᵥ F *ᵥ x).re = (star x ⬝ᵥ weylGramOver *ᵥ x).re
  rw [weylGramOver_eq_transpose_mul, he, star_mulVec, dotProduct_mulVec, dotProduct_mulVec,
    vecMul_vecMul]

def weylExpansion {P T : Type} [Fintype P] [Fintype T] {m : ℕ} {c : ℕ → ℝ}
    {sq stack coeff source branch penalty : ℝ}
    (α : P → T → ℂ) (v : P → T → WeylIndex n κ → ℂ) (x : P → T → ℕ → ℝ)
    (hsq : sq = ∑ p, weylNormSq (∑ t, α p t • v p t))
    (hp : (Fintype.card P : ℝ) ≤ exp stack)
    (hα : ∀ p, ∑ t, ‖α p t‖ ≤ exp (coeff / 2))
    (hin : ∀ p t, x p t 0 ≤ exp (source / 2))
    (he : ∀ p t j, j < m → x p t (j + 1) ≤ exp (c j / 2) * x p t j)
    (hout : ∀ p t, √(weylNormSq (v p t)) ≤ exp ((branch - penalty) / 2) * x p t m) :
    Expansion sq m c stack coeff source branch penalty where
  P := P
  T := T
  V := EuclideanSpace ℂ (ColumnFilling (fun _ : I => n) κ)
  z p := tensorMap n κ (∑ t, α p t • v p t)
  α := α
  v p t := tensorMap n κ (v p t)
  x := x
  squared := by simpa only [tensor_norm_sq] using hsq
  expansion p := by simp only [map_sum, map_smul]
  count := hp
  coefficients := hα
  short := hin
  step := he
  restrict p t := by
    simpa only [← tensor_norm_sq, Real.sqrt_sq (norm_nonneg _)] using hout p t

end Tensor

/-- The finite averaging and gluing coefficients contribute a square
when the Weyl norm is squared. -/
def coefficientCost (f m r M N : ℕ) : ℝ :=
  2 * ((3 * f * m * r ^ 2 : ℕ) * log M + (f * m * r : ℕ) * log N)

theorem coefficient_exp (f m r M N : ℕ) [NeZero M] [NeZero N] :
    exp (coefficientCost f m r M N / 2) =
      (M : ℝ) ^ (3 * f * m * r ^ 2) * (N : ℝ) ^ (f * m * r) := by
  rw [coefficientCost, mul_div_cancel_left₀ _ two_ne_zero, exp_add, exp_nat_mul, exp_nat_mul,
    exp_log (Nat.cast_pos.mpr (NeZero.pos M)), exp_log (Nat.cast_pos.mpr (NeZero.pos N))]

namespace Restriction

variable {E : Type} [Field E] [CMType E] (d : Restriction (InfinitePlace E))
    (X : ℕ → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The term at a stacked argument, after the integral branching matrix
and the normalization by the conjugate level generator. -/
def term (B : Matrix (WeylIndex Y d.output) (WeylIndex (X d.m) d.input) ℤ)
    (σ : ℂ →+* ℂ) (z : E) (ξ : WeylIndex (X d.m) d.input → ℂ) :
    WeylIndex Y d.output → ℂ :=
  σ ∘ (d.scalar (fun i => Φ i z) • (B.map (Int.cast : ℤ → ℂ) *ᵥ ξ))

/-- Choose one integral branch, valid for every column and embedding.
The data still needed are the actual expansion identity, the coefficient
sum bound, the short input estimate and the individual Schur steps.
The two index types encode evaluation arguments and class tuples. -/
theorem exists_expansion (hg : d.Grid) (hr : ∀ j, Fintype.card (X j) = d.rank j)
    (ι : Y ⊕ Unit ≃ X d.m)
    {D M N : ℕ} [NeZero D] [NeZero M] [NeZero N]
    (hD : (D : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (K : Subgroup (Gf E (X 0))) [Finite (StdClasses K)]
    (hK : principalLevel (X 0) (↑(M * N : ℕ) : 𝓞 E) ≤ K)
    (χ : K →* ℂ) (z : E) (hz : z * star z = N) :
    ∃ B : Matrix (WeylIndex Y d.output) (WeylIndex (X d.m) d.input) ℤ,
      SpansBranchingMaps (fun _ : InfinitePlace E => ι) d.twist d.twist (B.map (Int.cast : ℤ → ℂ)) ∧
      ∀ (P T : Type) [Fintype P] [Fintype T] (σ : ℂ →+* ℂ) (sq source : ℝ) (c : ℕ → ℝ)
        (α : P → T → ℂ) (ξ : P → T → ∀ j, WeylIndex (X j) d.input → ℂ),
        sq = ∑ p, weylNormSq (∑ t, α p t • d.term X B σ z (ξ p t d.m)) →
        Fintype.card P ≤ finrank ℂ (levelSpace (algFormRep d.input (d.sourceTwist 0)) K χ) →
        (∀ p, ∑ t, ‖α p t‖ ≤
          (M : ℝ) ^ (3 * Core.numInfPlaces E * d.m * Fintype.card (X d.m) ^ 2) *
          (N : ℝ) ^ (Core.numInfPlaces E * d.m * Fintype.card (X d.m))) →
        (∀ p t, √(weylNormSq (σ ∘ ξ p t 0)) ≤ exp (source / 2)) →
        (∀ p t j, j < d.m → √(weylNormSq (σ ∘ ξ p t (j + 1))) ≤
          exp (c j / 2) * √(weylNormSq (σ ∘ ξ p t j))) →
        Nonempty (Expansion sq d.m c
          (sourceCost (Core.numInfPlaces E) (Fintype.card (X 0)) D (M * N) d.a d.marks.card)
          (coefficientCost (Core.numInfPlaces E) d.m (Fintype.card (X d.m)) M N) source
          (d.cost (Fintype.card Y) N) (d.marks.card * d.a * log N)) := by
  have hy : Fintype.card Y + 1 = d.rank d.m := by
    simpa using (Fintype.card_congr ι).trans (hr d.m)
  obtain ⟨B, hB, hnorm⟩ := d.exists_map ι (d.below_terminal hg hy)
  refine ⟨B, hB, ?_⟩
  intro P T _ _ σ sq source c α ξ hsq hp hα hin hstep
  have h₀ : Fintype.card (X 0) = d.k := by simp [hr, rank]
  have hk : 1 < Fintype.card (X 0) := by
    rw [h₀]
    exact Nat.mul_le_mul_left 2 d.hK
  refine ⟨weylExpansion α (fun p t => d.term X B σ z (ξ p t d.m))
    (fun p t j => √(weylNormSq (σ ∘ ξ p t j))) hsq ?_ ?_ hin hstep ?_⟩
  · apply source_stack_exp hD hK hk _ hp
    exact fun i j _ hj => d.source_row i j (hj.trans_eq h₀)
  · rw [coefficient_exp]
    exact hα
  · intro p t
    exact hnorm σ (fun i => Φ i z) N (Nat.cast_pos.mpr (NeZero.pos N))
      (fun i => level_norm hz (Φ i) σ) (ξ p t d.m)

end Restriction

end Colmez.Arch
