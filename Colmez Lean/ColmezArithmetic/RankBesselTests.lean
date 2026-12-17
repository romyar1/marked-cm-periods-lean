import ColmezArithmetic.RankBesselScales
import ColmezArithmetic.RankBesselShape

/-!
# The scalar hypotheses for the marked real-place construction

We record the inequalities in the order and coefficient rings used
by the local Bessel existence theorem. The proofs use the actual field
degree, the actual singleton multiplicity at the chosen place, and
the rounded marked parameters.
-/

noncomputable section
open New NumberField SharedLean.CM Real
open scoped Classical

namespace Colmez.RankChain

structure BesselBounds (𝔰 : Shape) (b B : ℝ) (w f A L₀ : ℕ) : Prop where
  degree : 10 * 𝔰.r ^ 5 ≤ A
  offset : 1 ≤ B
  height : 3 * B + w ≤ b ^ 2
  ranks : 8 * 𝔰.n * 𝔰.r ≤ b
  total : 𝔰.r + 𝔰.k + L₀ ≤ b ^ 3
  excess : 10 ^ 21 * ((𝔰.r + 𝔰.k : ℝ) ^ 2 * (b ^ 3).log) ^ 3 ≤ A
  base : 72 ≤ b
  rank : 67 ≤ 𝔰.r
  length : 𝔰.r + L₀ + 1 ≤ b ^ 4
  places : 3 * 𝔰.r ^ 3 * f ≤ A
  positive : 1 ≤ L₀
  small : (L₀ : ℝ) ≤ b ^ 2
  schur : (𝔰.r + 1 : ℝ)^4 * (L₀ + 𝔰.r + 1 + 2 * 𝔰.n ^ 2 : ℕ) ≤ b ^ 5
  many : 4000 * 𝔰.n ≤ f

end Colmez.RankChain

namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (ha : ArchSize a.Q x)

include ha in
theorem bessel_bounds (hx' : 10^20 ≤ x)
    (hF : Fintype.card (InfinitePlace a.F) * a.Q ≤ x) (hc : D x * A x = T x)
    (v : InfinitePlace s.L) :
    BesselBounds (s.initialShape hx) (b a.Q x) (↑(o a.Q x + R x ^ 8) : ℝ)
      ((s.diagram hx).input v 1) s.f (R x ^ 7) (3 * Scales.a a.Q x) := by
  have hn := s.shape_n_le hx
  have hr := s.shape_r hx
  have hk := s.shape_k hx
  have hw : (s.diagram hx).input v 1 ≤ Scales.a a.Q x := by
    have h₁ : (s.diagram hx).k = k x := (half_ranks hx).1
    have h₂ := (k_bounds (by omega : 4 ≤ x)).1
    rw [(s.diagram hx).source_row v 1 (by omega), ite_eq_left rfl]
    change (if v ∈ s.long then Scales.a a.Q x else 0) ≤ _
    split_ifs <;> omega
  have hR := ha.bessel_rank_min
  have hB := ha.bessel_large
  have ha' := ha.weight_large
  obtain ⟨h₁,h₂,h₃⟩ := ha.bessel_charges
  obtain ⟨hf,hf'⟩ := s.bessel_degree hx' hF hc
  constructor
  · rw [hr]
    exact ha.bessel_degree_gap
  · exact_mod_cast (show 1 ≤ o a.Q x + R x ^ 8 by have := (Y_pos x).trans_le ha.short; omega)
  · exact_mod_cast (Nat.add_le_add_left hw (3 * (o a.Q x + R x ^ 8))).trans ha.bessel_linear
  · rw [hr]
    exact_mod_cast (Nat.mul_le_mul_right (R x) (Nat.mul_le_mul_left 8 hn)).trans ha.bessel_eight
  · rw [hr,hk]
    exact_mod_cast h₁
  · rw [hr,hk]
    simpa only [Nat.cast_pow] using ha.bessel_log hx'
  · exact_mod_cast (show 72 ≤ b a.Q x by omega)
  · omega
  · rw [hr]
    exact_mod_cast h₂
  · rw [hr]
    exact hf'
  · omega
  · exact_mod_cast (show 3 * Scales.a a.Q x ≤ b a.Q x ^ 2 by have := ha.bessel_square; omega)
  · rw [hr]
    have hh := Nat.mul_le_mul_left ((R x + 1)^4)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2))
        (3 * Scales.a a.Q x + R x + 1))
    exact_mod_cast hh.trans h₃
  · exact (Nat.mul_le_mul_left _ hn).trans hf

end Colmez.ChosenBottom.Stage
