import ColmezArithmetic.StageLocalValues
import ColmezArithmetic.LocalClassSpan
import ColmezArithmetic.StageFamilyExternal
import ColmezArithmetic.TerminalBlockPoint

/-!
# Restriction away from the terminal prime

The norm identity gives a unit at both conjugate places, so signed
determinant exponents cause no loss. The matrix of the last branching
map has rational integer entries.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales Terminal RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)


open SharedLean Submodule
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (p : Nat.Primes) [PadicPlace p.val]

local notation "O" => ValuationSubring.toSubring (embValRing (p := p.val))

theorem restriction_unit (hp : p ≠ s.terminal l) :
    ‖ιₚ (s.branchScalar hx l hc)‖ = 1 := by
  have hcop : p.val.Coprime l.N :=
    (Nat.coprime_primes p.property l.terminal.prime).mpr (fun h => hp (Subtype.ext h))
  let b := (s.branch hx l hc).restrictionFactor
  have hu (i : InfinitePlace s.L) : ‖ιₚ (Φ i (b : s.L))‖ = 1 := by
    let f := (ιₚ.comp (Φ i)).comp (algebraMap (𝓞 s.L) s.L)
    have hm : ‖f b‖ * ‖f (star b)‖ = 1 := by
      rw [← norm_mul,← map_mul,show b * star b = l.N from
        (s.branch hx l hc).restriction_norm,map_natCast,hcop.norm_natCast_eq_one ℂ_[p.val]]
    have h₁ : ‖f b‖ ≤ 1 := norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) b.property
    have h₂ : ‖f (star b)‖ ≤ 1 := norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) (star b).property
    exact le_antisymm h₁ (hm.ge.trans (mul_le_of_le_one_right (norm_nonneg _) h₂))
  unfold branchScalar Arch.Restriction.scalar
  rw [map_prod,norm_prod]
  exact Finset.prod_eq_one (fun i _ => by rw [map_zpow₀,norm_zpow,hu,_root_.one_zpow])

theorem branch_submodule (hp : p ≠ s.terminal l) (U : Submodule O ℂ)
    (v : s.Input hx (s.diagram hx).m → ℂ) (hv : ∀ j, v j ∈ U) :
    ∀ j, s.branchLinear hx l (s.branch hx l hc) v j ∈ U := by
  intro j
  change s.branchScalar hx l hc • (((s.branch hx l hc).B.map (Int.cast : ℤ → ℂ) *ᵥ v) j) ∈ U
  apply U.smul_mem (⟨s.branchScalar hx l hc,(s.restriction_unit hx l hc p hp).le⟩ : O)
  rw [mulVec,dotProduct]
  refine sum_mem fun i _ => ?_
  exact smul_mem U (⟨((s.branch hx l hc).B j i : ℂ),intCast_mem _ _⟩ : O) (hv i)

end Colmez.ChosenBottom.Stage
