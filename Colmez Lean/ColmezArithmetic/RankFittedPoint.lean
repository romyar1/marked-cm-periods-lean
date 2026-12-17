import ColmezArithmetic.RankInitialPoint
import ColmezArithmetic.RankPointLattice
import ColmezArithmetic.RankReindexPoint

/-!
# The finite fit of the initial Bessel space

In the standard Bessel indexing the initial point differs from the
filling basis by a scalar idele, the inverse compact scalar and a
single integral correction reducing to the identity on both halves.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (η : unitary (𝔸f s.L))
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

local notation "D₀" => s.fillingData hx l hc h B
local notation "𝔰" => s.initialShape hx

private theorem cancelOrder {A B C : Type} (d : A ≃ B) (f : A ≃ C) :
    d.trans (f.symm.trans d).symm = f := by
  ext i
  simp

set_option maxHeartbeats 900000 in
theorem fillingData_basis :
    gradedLatticeBasis ((Equiv.sumCongr (s.compactOrder hx) (Equiv.refl _)).trans
      (s.fillingIndex hx l Y F)) 1 (D₀).piN η (D₀).defectIdele =
      (Unitary.toUnits η • (toBesselH 𝔰 ((D₀).N : 𝔸f s.L)
        (scalarFin (𝔰).κ η)⁻¹).1 * (D₀).latticeBasis).1 := by
  rw [fillingIndex, initialIndex]
  erw [cancelOrder]
  refine graded_basis D₀ _ ?_ ?_ ?_ ?_ (s.compactOrder hx) (s.compactOrder_last hx) _ _
  all_goals intro i; rfl

set_option maxHeartbeats 1400000 in
theorem fillingData_point (hp : s.InitialPoint hx l hc η Y F) :
    ∃ k : intGL (𝔰).BesselIndex (Ô s.L),
      (∀ (i : Fin 2) (w : (D₀).chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
      ∃ u : (𝔸f s.L)ˣ, (s.fillingSpace hx l Y F).xFin =
        u • (toBesselH 𝔰 ((D₀).N : 𝔸f s.L) (scalarFin (𝔰).κ η)⁻¹).1 *
          (D₀).latticeBasis * k.1 := by
  obtain ⟨k,hk,hx'⟩ := reindex_point (s.initialPlace hx l hc) F.indexEquiv (s.compactOrder hx)
    (s.initialIndex hx l Y F).symm (s.initial_shape_length hx) ((s.triangle Y).space 0 0)
    1 (D₀).piN (D₀).defectIdele η hp
  refine ⟨k,fun i w ↦ hk ⟨i,w⟩,Unitary.toUnits η,Units.ext ?_⟩
  exact hx'.trans (congrArg (· * k.val.val) (s.fillingData_basis hx l hc h Y F η B))

end Colmez.ChosenBottom.Stage
