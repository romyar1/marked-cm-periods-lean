import ColmezArithmetic.ArchExpansion

/-!
# All multiplicities in the class expansion

For each external coefficient there is one summand for every gluing
vector and every tuple of integrated classes. The M and N powers bound
the sum for a fixed class tuple. In the full triangle inequality we
also charge twice the sum of the level log counts to the squared norm.
The gluing vector types follow the convention in Axiom Math's
`New.UpperBound.Divisibility.ChainDatumExpansion` at c578e9b1.
-/

noncomputable section
namespace Colmez.Arch

open New NumberField Finset Fintype Module Real

variable {E : Type} [Field E] [CMType E]
    (X : ℕ → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (W : Type) [Fintype W] [DecidableEq W]
    (L : ∀ j, Subgroup (Gf E (X j))) [∀ j, Fintype (StdClasses (L j))]

/-- One residue vector at every chosen place for each middle rank. -/
abbrev Gluing (m N : ℕ) := ∀ i : Fin (m / 2), X (2 * i.val + 1) → W → ZMod N

/-- The classes in the explicit sum have ranks n₀ through n_{m−1}. -/
abbrev ClassTuple (m : ℕ) := ∀ j : Fin m, StdClasses (L j.val)

theorem card_gluing_le {m N f : ℕ} [NeZero N] (hW : Fintype.card W ≤ f)
    (hX : ∀ j ≤ m, Fintype.card (X j) ≤ Fintype.card (X m)) :
    Fintype.card (Gluing X W m N) ≤ N ^ (f * m * Fintype.card (X m)) := by
  have hb (i : Fin (m / 2)) :
      Fintype.card (X (2 * i.val + 1) → W → ZMod N) ≤ N ^ (f * Fintype.card (X m)) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    exact Nat.pow_le_pow_right NeZero.one_le (Nat.mul_le_mul hW (hX _ (by omega)))
  unfold Gluing
  rw [Fintype.card_pi]
  refine (Finset.prod_le_pow_card _ _ _ (fun i _ => hb i)).trans ?_
  rw [card_univ, Fintype.card_fin, ← pow_mul, mul_right_comm f]
  exact Nat.pow_le_pow_right NeZero.one_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.div_le_self m 2)))

/-- The additional term `2 ∑ log(#classes)` accounts for all repetitions
of the same exterior coefficient when using the triangle inequality. -/
def classCoefficientCost (f m D M N : ℕ) :=
  coefficientCost f m (Fintype.card (X m)) M N +
    2 * ∑ j : Fin m, classCost f (Fintype.card (X j.val)) D (M * N)

theorem all_coefficients {m D M N : ℕ} [NeZero D] [NeZero M] [NeZero N]
    (hD : (D : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (hL : ∀ j < m, principalLevel (X j) (↑(M * N : ℕ) : 𝓞 E) ≤ L j)
    (hW : Fintype.card W ≤ Core.numInfPlaces E)
    (hX : ∀ j ≤ m, Fintype.card (X j) ≤ Fintype.card (X m))
    {Z : Type} [Fintype Z] (ψ : Z → ℂ)
    (hψ : ∑ z, ‖ψ z‖ ≤ (M : ℝ) ^ (3 * Core.numInfPlaces E * m * Fintype.card (X m) ^ 2)) :
    (∑ t : Z × Gluing X W m N × ClassTuple X L m, ‖ψ t.1‖) ≤
      exp (classCoefficientCost X (Core.numInfPlaces E) m D M N / 2) := by
  have hg : (Fintype.card (Gluing X W m N) : ℝ) ≤
      (N : ℝ) ^ (Core.numInfPlaces E * m * Fintype.card (X m)) := by
    exact_mod_cast card_gluing_le (N := N) X W hW hX
  have hc := class_tuple_exp (m := fun j : Fin m => X j.val)
    (fun j => L j.val) hD (fun j => hL j.val j.isLt)
  rw [classCoefficientCost, add_div, mul_div_cancel_left₀ _ two_ne_zero, exp_add, coefficient_exp]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    ← Finset.mul_sum]
  rw [mul_comm _ (∑ z, ‖ψ z‖), ← mul_assoc]
  exact mul_le_mul (mul_le_mul hψ hg (by positivity) (by positivity)) hc
    (by positivity) (by positivity)

/-- The complete index set of the explicit sum on a pure source
column. The first factor labels the external displacement tuples. -/
abbrev Terms (Z : Type) (m N : ℕ) := Z × Gluing X W m N × ClassTuple X L m

namespace Restriction

variable (d : Restriction (InfinitePlace E)) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- This version requires only the external coefficient bound from
the comparison theorem. The gluing multiplicity and all intermediate
class counts are included in the resulting budget. -/
theorem exists_common_expansion (hg : d.Grid) (hr : ∀ j, Fintype.card (X j) = d.rank j)
    (ι : Y ⊕ Unit ≃ X d.m)
    {D M N : ℕ} [NeZero D] [NeZero M] [NeZero N]
    (hD : (D : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (hW : Fintype.card W ≤ Core.numInfPlaces E)
    (z : E) (hz : z * star z = N) :
    ∃ B : Matrix (WeylIndex Y d.output) (WeylIndex (X d.m) d.input) ℤ,
      d.Equivariant ι B ∧
      SpansBranchingMaps (fun _ : InfinitePlace E => ι) d.twist d.twist (B.map (Int.cast : ℤ → ℂ)) ∧
      ∀ (L : ∀ j, Subgroup (Gf E (X j))) [∀ j, Fintype (StdClasses (L j))],
      (∀ j < d.m, principalLevel (X j) (↑(M * N : ℕ) : 𝓞 E) ≤ L j) →
      ∀ (χ : L 0 →* ℂ) (P Z : Type) [Fintype P] [Fintype Z] (σ : ℂ →+* ℂ) (sq source : ℝ) (c : ℕ → ℝ)
        (ψ : Z → ℂ) (ξ : P → Terms X W L Z d.m N → ∀ j, WeylIndex (X j) d.input → ℂ),
        sq = ∑ p, weylNormSq (∑ t : Terms X W L Z d.m N,
          ψ t.1 • d.term X B σ z (ξ p t d.m)) →
        Fintype.card P ≤ finrank ℂ (levelSpace (algFormRep d.input (d.sourceTwist 0)) (L 0) χ) →
        (∑ u, ‖ψ u‖) ≤ (M : ℝ) ^ (3 * Core.numInfPlaces E * d.m * Fintype.card (X d.m) ^ 2) →
        (∀ p t, √(weylNormSq (σ ∘ ξ p t 0)) ≤ exp (source / 2)) →
        (∀ p t j, j < d.m → √(weylNormSq (σ ∘ ξ p t (j + 1))) ≤
          exp (c j / 2) * √(weylNormSq (σ ∘ ξ p t j))) →
        Nonempty (Expansion sq d.m c
          (sourceCost (Core.numInfPlaces E) (Fintype.card (X 0)) D (M * N) d.a d.marks.card)
          (classCoefficientCost X (Core.numInfPlaces E) d.m D M N) source
          (d.cost (Fintype.card Y) N) (d.marks.card * d.a * log N)) := by
  have hy : Fintype.card Y + 1 = d.rank d.m := by
    simpa using (Fintype.card_congr ι).trans (hr d.m)
  obtain ⟨B, hcov, hB, hnorm⟩ := d.exists_equivariant_map ι (d.below_terminal hg hy)
  refine ⟨B, hcov, hB, ?_⟩
  intro L _ hL χ P Z _ _ σ sq source c ψ ξ hsq hp hψ hin hstep
  have h₀ : Fintype.card (X 0) = d.k := by simp [hr, rank]
  have hk : 1 < Fintype.card (X 0) := by rw [h₀]; exact Nat.mul_le_mul_left 2 d.hK
  have hm : 0 < d.m := card_pos.mpr ⟨d.k, d.start⟩
  have hX (j) (hj : j ≤ d.m) : Fintype.card (X j) ≤ Fintype.card (X d.m) := by
    rw [hr, hr]
    exact (d.rank_strict hg).monotone hj
  refine ⟨weylExpansion (fun (_ : P) (t : Terms X W L Z d.m N) => ψ t.1)
    (fun p t => d.term X B σ z (ξ p t d.m))
    (fun p t j => √(weylNormSq (σ ∘ ξ p t j))) hsq ?_ ?_ hin hstep ?_⟩
  · apply source_stack_exp hD (hL 0 hm) hk _ hp
    exact fun i j _ hj => d.source_row i j (hj.trans_eq h₀)
  · exact fun _ => all_coefficients X W L hD hL hW hX ψ hψ
  · intro p t
    exact hnorm σ (fun i => Φ i z) N (Nat.cast_pos.mpr (NeZero.pos N))
      (fun i => level_norm hz (Φ i) σ) (ξ p t d.m)

/-- This version requires only the external coefficient bound from
the comparison theorem. The gluing multiplicity and all intermediate
class counts are included in the resulting budget. -/
theorem exists_class_expansion (hg : d.Grid) (hr : ∀ j, Fintype.card (X j) = d.rank j)
    (ι : Y ⊕ Unit ≃ X d.m)
    {D M N : ℕ} [NeZero D] [NeZero M] [NeZero N]
    (hD : (D : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (hL : ∀ j < d.m, principalLevel (X j) (↑(M * N : ℕ) : 𝓞 E) ≤ L j)
    (hW : Fintype.card W ≤ Core.numInfPlaces E)
    (χ : L 0 →* ℂ) (z : E) (hz : z * star z = N) :
    ∃ B : Matrix (WeylIndex Y d.output) (WeylIndex (X d.m) d.input) ℤ,
      SpansBranchingMaps (fun _ : InfinitePlace E => ι) d.twist d.twist (B.map (Int.cast : ℤ → ℂ)) ∧
      ∀ (P Z : Type) [Fintype P] [Fintype Z] (σ : ℂ →+* ℂ) (sq source : ℝ) (c : ℕ → ℝ)
        (ψ : Z → ℂ) (ξ : P → Terms X W L Z d.m N → ∀ j, WeylIndex (X j) d.input → ℂ),
        sq = ∑ p, weylNormSq (∑ t : Terms X W L Z d.m N,
          ψ t.1 • d.term X B σ z (ξ p t d.m)) →
        Fintype.card P ≤ finrank ℂ (levelSpace (algFormRep d.input (d.sourceTwist 0)) (L 0) χ) →
        (∑ u, ‖ψ u‖) ≤ (M : ℝ) ^ (3 * Core.numInfPlaces E * d.m * Fintype.card (X d.m) ^ 2) →
        (∀ p t, √(weylNormSq (σ ∘ ξ p t 0)) ≤ exp (source / 2)) →
        (∀ p t j, j < d.m → √(weylNormSq (σ ∘ ξ p t (j + 1))) ≤
          exp (c j / 2) * √(weylNormSq (σ ∘ ξ p t j))) →
        Nonempty (Expansion sq d.m c
          (sourceCost (Core.numInfPlaces E) (Fintype.card (X 0)) D (M * N) d.a d.marks.card)
          (classCoefficientCost X (Core.numInfPlaces E) d.m D M N) source
          (d.cost (Fintype.card Y) N) (d.marks.card * d.a * log N)) := by
  obtain ⟨B, -, hB, h⟩ := d.exists_common_expansion X W hg hr ι (M := M) hD hW z hz
  exact ⟨B, hB, h L hL χ⟩

end Restriction

end Colmez.Arch
