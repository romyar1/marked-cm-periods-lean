import ColmezArithmetic.TerminalPrimitiveJets
import ColmezArithmetic.TerminalVacuumMove

/-!
# A Schur matrix at an integral adelic pair

The rank-one input is independent of the ranks, the partitions,
the cusp characters, the compact level and the adelic points.
-/
noncomputable section
open New New.Space New.stdLattice NumberField Matrix
open scoped Classical
namespace Colmez.Terminal
variable {E m n : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {d : 𝔸f E} {t : InfinitePlace E → ℂ} {c : ℂ}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {κ : InfinitePlace E → ℕ → ℕ} {e ea eb : InfinitePlace E → ℤ}
    {a b : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hκ : IsLiftWeight n m κ eb e) (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (K : Subgroup (Gf E n)) (u : InfinitePlace E → ℂ)

local notation "V₀" => Space.hom (stdSpace E n) (stdSpace E m)
local notation "T₀" => thetaKernel hκ (fun i => u i * t i) ha hb K

set_option maxHeartbeats 1300000 in
theorem entry_estimate (h : OneVariable (p := p) d t c)
    (hu : ∀ i, ‖ιₚ (u i)‖ ≤ 1) (hd : d ∈ Ô E)
    {x : m × n → 𝔸f E} (hx : x ∈ localPeriods (m × n) p d)
    {v : (V₀).finitePart}
    (hv : v.val = (V₀).finHeisenbergOp x (c ^ Fintype.card (m × n) • (V₀).vacElem))
    {g : Gf E n} {g' : Gf E m} (hg : g ∈ integralAbove n p) (hg' : g' ∈ integralAbove m p)
    (j : WeylIndex n κ) (i : WeylIndex m κ) :
    ‖ιₚ ((T₀).jetMap ((T₀).ω (g,g') v) (Pi.single j 1) i)‖ ≤ 1 := by
  let F := pairWeil (stdSpace E n) (stdSpace E m) a b ((1,g),1,g') v.val
  have hF : F ∈ shifts (p := p) V₀ (c ^ Fintype.card (m × n)) d := by
    unfold F
    rw [hv]
    exact pair_shift _ ha hb hg hg' hd hx
  have hm := (derivative_span V₀ h hF).rescale
    (t := fun w : InfinitePlace E × m × n => u w.1) (fun w => hu w.1)
  rw [← jetSeriesPi_mul_eq_rescale] at hm
  change ‖ιₚ ((schurJet κ ((V₀).jetSeriesPi (fun i => u i * t i) F) *ᵥ Pi.single j 1) i)‖ ≤ 1
  rw [mulVec_single_one]
  exact hm.schur_le hκ.1 i j

end Colmez.Terminal
