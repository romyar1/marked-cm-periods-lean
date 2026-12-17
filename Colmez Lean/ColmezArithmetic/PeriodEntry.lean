import ColmezArithmetic.PeriodRatios

/-!
# Rational class functions and normalized marked logarithms

A comparison of an ordered pair gives a number attached to a
rational-valued function on the absolute Galois group. Its value
is unchanged by rescaling the algebraic differentials or by changing
the trace-dual Betti generators.
-/
noncomputable section
open SharedLean.CM NumberField Module
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [IsGalois ℚ K]
local notation "G" => (K ≃ₐ[ℚ] K)

def rationalMark (j : K →ₐ[ℚ] Qbar) (S : Set (E →ₐ[ℚ] K)) (τ : E →ₐ[ℚ] K)
    (g : Qbar ≃ₐ[ℚ] Qbar) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * ∑ s : G, if (s * restrictAlong j g * s⁻¹) • τ ∈ S then 1 else 0

theorem rationalMark_cast (j : K →ₐ[ℚ] Qbar) (S : Set (E →ₐ[ℚ] K)) (τ : E →ₐ[ℚ] K) :
    (fun g => algebraMap ℚ ℂ (rationalMark j S τ g)) = pullAlong j (marked S τ) := by
  funext g
  change _ = av (markedRaw S τ) (restrictAlong j g)
  simp only [rationalMark,map_mul,map_inv₀,map_natCast,map_sum,apply_ite (algebraMap ℚ ℂ),
    map_one,map_zero,av_apply,markedRaw,ind]

namespace CMModel.Betti
variable [IsCMField E] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {B : CMModel η S}
    (b : B.Betti) (i : Fin B.n)

def markedLog : ℝ :=
  (b.arch i - (idealLog (projectedIdeal (splitType η S) (B.τ i)) - idealLog (fullIdeal (B.τ i)) +
    idealLog (projectedIdeal (splitType η S)ᶜ (dualLabel (B.τ i))))) / 2

omit [IsGalois ℚ K] in
theorem markedLog_eq (b' : B.Betti) : b.markedLog i = b'.markedLog i := by
  have he : b.arch i = b'.arch i := by linarith only [b.degree i,b'.degree i]
  unfold markedLog
  rw [he]

omit [IsGalois ℚ K] in
theorem symbol_markedLog (P : Functional G) (x y : B.Lˣ) :
    b.Symbol P i x y ↔ P (marked (splitType η S) (B.τ i)) = (b.markedLog i : ℂ) := by
  rw [b.symbol_iff,markedLog]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sub,Complex.ofReal_add]
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0),mul_comm _ (2 : ℂ)]

omit [IsGalois ℚ K] in
theorem opposite_of_normalized {P : Functional G} (hn : P 1 = (Real.log (2 * π) : ℂ))
    {x y : B.Lˣ} (h : b.Symbol P i x y) : b.OppositeSymbol i x y P := by
  have hh := congrArg (fun r : ℝ => (r : ℂ)) (b.ratio_add_reverse i x y)
  dsimp only [Symbol] at h
  dsimp only [OppositeSymbol]
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
  rw [← marked_opposite_add η S (B.τ i),map_add] at hn
  linear_combination 2 * hn - h - hh

end CMModel.Betti
end Colmez
