import ColmezArithmetic.RankFillingData
import ColmezArithmetic.RankStageSign
import New.Spanning.Bessel.LargeFunction

/-!
# The source dimension of the marked filling

The change to Schur coordinates is invertible at each infinite
place. The tensor product therefore has exactly the marked
one-row multiplicity, and the full source has the dimension
already used in the lower bound.
-/

noncomputable section
open New New.DiscreteSeries NumberField SharedLean.CM Finset
open scoped Classical

namespace Colmez.RankFilling

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [UnitarySignFrame 𝔰 ε] {B : BesselSystem 𝔰 b f} {l : HCParam ε} {kw : ℕ → ℕ}

theorem card_schur (h : Filling.IsDiscreteSeriesBessel B l kw) :
    Fintype.card B.Index = Fintype.card (BasisTableau 𝔰.κ (Fintype.card 𝔰.κ) kw) := by
  obtain ⟨A,A',h₁,h₂,_⟩ := h.exists_conj_rep_eq_schur
  rw [A'.square_of_invertible A h₂ h₁]
  exact Fintype.card_congr (Equiv.piUnique _)

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

def RealType : Prop :=
  letI := s.fillingFrame hx l Y F
  ∀ v, Filling.IsDiscreteSeriesBessel (B v) (s.fillingParam hx l Y F v) ((s.diagram hx).input v)

local notation "D₀" => s.fillingData hx l hc h B

omit [WeilData s.L] in
theorem input_count : Fintype.card (s.Input hx 0) =
    ((k x + Scales.a a.Q x - 1).choose (Scales.a a.Q x)) ^ s.long.card := by
  have hk : 1 < Fintype.card (Rows x 0) := by
    rw [row_zero]
    exact lt_of_lt_of_le (by omega) (k_bounds (by omega)).1
  have hn : Fintype.card (Rows x 0) = (s.diagram hx).k :=
    (row_zero (x := x)).trans (half_ranks hx).1.symm
  have he := Arch.card_source_weight hk (s.diagram hx).a (s.diagram hx).marks
    (κ := (s.diagram hx).input) (fun i j _ hj ↦ (s.diagram hx).source_row i j (hj.trans_eq hn))
  rw [row_zero] at he
  exact he

omit [WeilData s.L] in
include h in
theorem input_count_le : Fintype.card (s.Input hx 0) ≤ b a.Q x ^ (2 * k x * s.f) := by
  rw [s.input_count hx]
  have h₁ : k x ≤ b a.Q x :=
    (k_bounds (by omega : 4 ≤ x)).2.trans (h.toArchSize.bessel_small (by decide))
  have h₂ := h.toArchSize.bessel_square
  have h₃ : b a.Q x ≤ Scales.a a.Q x := Nat.le_mul_of_pos_left _ (by omega : 0 < x)
  have h₄ : (k x + Scales.a a.Q x - 1).choose (Scales.a a.Q x) ≤
      (b a.Q x ^ 2) ^ k x := by
    grw [Nat.sub_le, ← Nat.choose_symm_add, Nat.choose_le_pow, show k x + Scales.a a.Q x ≤ b a.Q x ^ 2 by omega]
  have hc₀ : s.long.card ≤ s.f := Finset.card_le_univ _
  rw [pow_mul, pow_mul]
  exact (Nat.pow_le_pow_left h₄ _).trans
    (Nat.pow_le_pow_right (by have := b_pos a.Q_pos x; positivity) hc₀)

variable (hB : s.RealType hx l Y F B)
include hB

theorem fillingData_coord : Fintype.card (D₀).BesselCoord = Fintype.card (s.Input hx 0) := by
  let := s.fillingFrame hx l Y F
  unfold Filling.BesselCoord Input WeylIndex WeylIndexFamily
  rw [Fintype.card_pi, Fintype.card_pi]
  exact Finset.prod_congr rfl fun v _ ↦ card_schur (hB v)

theorem fillingData_coord_le :
    (Fintype.card (D₀).BesselCoord : ℝ) ≤ (D₀).b ^ (2 * (s.initialShape hx).k * s.f) := by
  rw [s.fillingData_coord hx l hc h Y F B hB, s.shape_k hx, s.fillingData_b]
  exact_mod_cast s.input_count_le hx h

attribute [local instance] LevelsData.classes

theorem fillingData_dimension :
    (D₀).sourceDim = s.dimension hx l (s.levels hx l hc) := by
  unfold Filling.sourceDim dimension indices BasisIndex
  rw [s.fillingData_coord hx l hc h Y F B hB, Fintype.card_prod]
  exact congrArg (· * Fintype.card (s.Input hx 0)) (Fintype.card_congr (Equiv.refl _))

theorem fillingData_positive : 0 < (D₀).sourceDim :=
  (s.fillingData_dimension hx l hc h Y F B hB).symm ▸ s.dimension_pos hx l (s.levels hx l hc)

end Colmez.ChosenBottom.Stage
