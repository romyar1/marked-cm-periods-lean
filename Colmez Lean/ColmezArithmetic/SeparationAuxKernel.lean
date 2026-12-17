import ColmezArithmetic.SeparationAuxStage
import ColmezArithmetic.StageSums

/-!
# The upper theta kernels at the marked weights

Index r refers to the edge from row r to row r+1. Both ends are
twists of the character of index r+1. Their weights match the two
determinant exponents of the actual restriction diagram.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))

private theorem half_row (hx : 8 ≤ x) (r : ℕ) :
    Fintype.card (Rows x r) / 2 = k x / 2 + r * ((Scales.t x + 1) / 2) := by
  rw [Fintype.card_fin]
  have h : k x + r * (Scales.t x + 1) = (k x / 2 + r * ((Scales.t x + 1) / 2)) * 2 := by
    rw [mul_comm _ 2, mul_add 2, (half_ranks hx).1, mul_left_comm 2 r, (half_ranks hx).2]
  rw [h, Nat.mul_div_cancel _ two_pos]

def auxiliaryScale (v : InfinitePlace s.L) : ℂ := Φ v (b₀.aux : s.L)

theorem scale_norm (ρ : ℂ →+* ℂ) (v : InfinitePlace s.L) :
    ‖ρ (s.auxiliaryScale hx l b₀ v)‖ ^ 2 = ((l.p₀ * l.p₁ : ℕ) : ℝ) := by
  have h : (b₀.aux : s.L) * star (b₀.aux : s.L) = ((l.p₀ * l.p₁ : ℕ) : s.L) := by
    rw [← coe_star_ringOfIntegers]
    change ((b₀.aux * star b₀.aux : 𝓞 s.L) : s.L) = _
    rw [b₀.aux_norm]
    simp
  exact Arch.Restriction.level_norm h (Φ v) ρ

variable [WeilData s.L]

def arrowChar (r : ℕ) (n : Type) [Fintype n] : AutChar s.L :=
  rankTwist (u.μ (o a.Q x) (R x ^ 8) (r + 1)) n

theorem arrow_source (r : ℕ) :
    (s.arrowChar u r (Rows x r)).HasWeight ((s.diagram hx).sourceTwist (r + 1)) (u.ψ ^ (r + 1)) := by
  apply (u.left_weight (o a.Q x) (R x ^ 8) (r + 1) (Fintype.card (Rows x r))).of_weight_eq
  funext v
  rw [half_row hx]
  change _ = if r + 1 = 0 then 0 else
    (↑(k x / 2) : ℤ) + ((↑(r + 1 : ℕ) : ℤ) - 1) * ↑((Scales.t x + 1) / 2) -
      (↑(o a.Q x) + (2 * (↑(r + 1 : ℕ) : ℤ) + 1) * ↑(R x ^ 8))
  rw [ite_eq_right (Nat.succ_ne_zero _)]
  push_cast
  ring

theorem arrow_target (r : ℕ) :
    (s.arrowChar u r (Rows x (r + 1))).HasWeight ((s.diagram hx).pairTwist r) (u.ψ ^ (r + 1)) := by
  apply (u.left_weight (o a.Q x) (R x ^ 8) (r + 1) (Fintype.card (Rows x (r + 1)))).of_weight_eq
  funext v
  rw [half_row hx]
  change _ = (↑(k x / 2) : ℤ) + ((r : ℤ) + 1) * ↑((Scales.t x + 1) / 2) -
    (↑(o a.Q x) + (2 * (r : ℤ) + 3) * ↑(R x ^ 8))
  push_cast
  ring

abbrev arrowSpace (r : ℕ) := (stdSpace s.L (Rows x r)).hom (stdSpace s.L (Rows x (r + 1)))

/-- The analytic kernel, with its adelic action and rational equivariance. -/
def upperKernel (r : ℕ) (hr : r < m x) (z : InfinitePlace s.L → ℂ) :
    Kernel (Rows x r) (Rows x (r + 1)) (s.diagram hx).input ((s.diagram hx).sourceTwist r)
      ((s.diagram hx).sourceTwist (r + 1)) (d.L r) (s.arrowSpace r).finitePart :=
  thetaKernel ((s.diagram hx).lift_weight (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
      (s.row_rank hx r) (s.row_rank hx (r + 1)))
    (fun v => s.auxiliaryScale hx l b₀ v * z v) (s.arrow_source hx u r) (s.arrow_target hx u r) (d.L r)

end Colmez.ChosenBottom.Stage
