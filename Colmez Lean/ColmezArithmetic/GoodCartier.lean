import ColmezArithmetic.GoodPairs
import ColmezArithmetic.GoodMultiplication
import ColmezArithmetic.GoodLaws
import ColmezArithmetic.GoodDiagonal

/-!
# The good-prime construction from one cubical frame on the Cartier disc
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

open Local.Good MvPowerSeries

variable {I m n : Type} [Fintype I] [DecidableEq I] [Fintype m] [DecidableEq m] [Fintype n]
    (e : I ≃ InfinitePlace s.L)

/-- The geometric comparison identities for a single normalized
rigidified frame in scaled Lie coordinates. They precede all
restrictions, projections, direction changes and jet truncations. -/
structure CartierFrame (U : MvPowerSeries I ℂ_[p.val]) : Prop where
  origin : constantCoeff U = 1
  cube : Cubical U
  square : SquareLaw U
  adjoint : ∀ z : 𝓞 s.L, Adjoint U (fun i => s.valueAt M B p ι (e i) z)
    (fun i => s.dualValueAt M B p ι (e i) z)

namespace CartierFrame

variable {s M B p ι e} {U : MvPowerSeries I ℂ_[p.val]} (h : s.CartierFrame M B p ι e U)

def pairs : s.PairFamily M B p ι e where
  F j := Local.Good.restriction U j.1 j.2
  properties _ := ⟨restriction_origin h.origin _ _, restriction_cube h.origin h.cube _ _,
    fun z => restriction_adjoint h.origin (h.adjoint z) _ _⟩
  axes _ := restriction_axes h.origin _ _

def matrix (u : Local.Lists I n m (valRingCp p.val)) : s.PairFrame M B p ι e u where
  A := h.pairs
  U c := U.subst (fun i => Local.coordinates u i c)
  normalized c := (Local.Ordinary.origin_subst _ (admissible_coordinates u c).zero _).trans h.origin
  square c := diagonal_jets h.origin h.cube h.square (admissible_coordinates u c) _

include h in
omit [IsGalois ℚ K] in
theorem translated (u : Local.Lists I n m (valRingCp p.val)) {t : I → ℂ_[p.val]}
    {G : MvPowerSeries (I × m × n) ℂ_[p.val]} (hG : SectionExpansion U t G) :
    (h.matrix u).primitive.ThetaExpansion (Local.pullback (Local.scaled t u) G) :=
  hG.pull u

end CartierFrame

variable (L : Local.Family I p.val)

/-- A common scale and a common frame for the whole family of
original sections on the matrix. -/
def CartierData : Prop :=
  ∃ (t : I → ℂ_[p.val]) (U : MvPowerSeries I ℂ_[p.val]),
    (∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) ∧
    s.CartierFrame M B p ι e U ∧ ∀ j, DisplacedExpansion U t (L.F j)

omit [IsGalois ℚ K] in
theorem primitiveData_of_cartier (h : s.CartierData M B p ι e L) :
    s.PrimitiveData M B p ι e L := by
  obtain ⟨t,U,ht,hU,hG⟩ := h
  exact ⟨t,ht,fun u => ⟨(hU.matrix u).primitive,fun j =>
    hU.translated u ((hG j).sections hU.origin hU.cube hU.square)⟩⟩
end Colmez.ChosenBottom.Stage
