import ColmezArithmetic.LocalCellProduct
import ColmezArithmetic.LocalEdgeSpan
import ColmezArithmetic.GoodCommonJet
import New.Derivatives.Vacuum.RankOneMarkedTranslates

/-!
# The ordinary translated matrix in a common frame

The complex product formula is Axiom Math's rank-one factorization of
the translated vacuum. The field comparison and insertion of each
cell commute by the substitution formula.
-/
noncomputable section
open New New.Space NumberField MvPowerSeries
open scoped Classical
namespace Colmez.Local
open Good Ordinary FrameReading
variable {E : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime]
    {m n T : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype T]
    {A : Parameters (InfinitePlace E) T p} {U : MvPowerSeries (InfinitePlace E) ℂ_[p]}

set_option maxHeartbeats 700000 in
theorem matrix_of_primitive (η : ℂ ≃+* PadicAlgCl p) (β : 𝓞 E) (t : InfinitePlace E → ℂ)
    (c : ℂ) (x : m × n → 𝔸f E)
    (h : ∀ j, SmoothDisplacement A U
      (MvPowerSeries.map (complexToCp η) (primitiveJet β t c (x j)))) :
    SmoothMatrix A U (MvPowerSeries.map (complexToCp η)
      (shiftSeries (fun i => Φ i (β : E) * t i) c x)) := by
  unfold shiftSeries
  rw [New.jetSeriesPi_rho_finVec_vacuum_prod]
  exact smoothMatrix_product (complexToCp η) _ h

end Colmez.Local
