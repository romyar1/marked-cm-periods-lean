import ColmezArithmetic.GoodFamily
import ColmezArithmetic.GoodColumns

/-!
# From the restricted bivariate series to the primitive matrix frame
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Fixed Local.Good MvPowerSeries MatrixCongruence

variable {I n m : Type} [Fintype I] [DecidableEq I] [Fintype n] [Fintype m] [DecidableEq m]
    (e : I ≃ InfinitePlace s.L) (u : Local.Lists I n m (valRingCp p.val))
local notation "H₀" => Scales.boxes a.Q s.f x

/-- One collection of pair restrictions shared by all matrix cells.
The diagonal comparison is made before any projection onto rays. -/
structure PairFrame where
  A : s.PairFamily M B p ι e
  U : m × n → MvPowerSeries (Local.Variables I m) ℂ_[p.val]
  normalized : ∀ c, constantCoeff (U c) = 1
  square : ∀ c, Compared (integralJets (Local.Variables I m) (valRingCp p.val) H₀)
    (MatrixCongruence.jet H₀ (U c) ^ 2) (A.diagonal (fun i => Local.coordinates u i c))

namespace PairFrame

variable {s M B p ι e u} (D : s.PairFrame M B p ι e u)

def primitive : s.PrimitiveFrame M B p ι e u where
  count := Fintype.card D.A.Entry
  ray := D.A.numbered
  U := D.U
  normalized := D.normalized
  diagonal c := (D.square c).trans (D.A.numbered_compare (fun i => Local.coordinates u i c)
    (fun i => Local.coordinates_zero u i c) (fun i => Local.coordinates_integral u i c H₀))

end PairFrame
end Colmez.ChosenBottom.Stage
