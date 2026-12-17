import ColmezArithmetic.SeparationWeilTorsionTest
import ColmezArithmetic.SeparationWeilOrdinary

/-!
# From finite level structure to the polarized marking

The only test on periods at the distinguished embedding is that one
specified point at each level is killed by that level. The normalized
Weil pairings then determine the full period lattice of the torus.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Poincare
open IntegralSection Refinement WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
    {J : Type} (M : LineBundle B.A.left J)

local notation "F" => axisMap B U e i hs
local notation "D" => diagonalLine (associated M) (characteristic E)

structure FiniteMarking (k : J) : Prop where
  polarized : PolarizedClass B σ E M.picClass
  inside : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (M.opens k)
  torsion : ∀ (N : ℕ) (hN : N ≠ 0), N • generatorImage F hN = 0
  pairing : FinitePairing (B := B) D F

variable {U e i hs M} {k : J} (Q : FiniteMarking U e i hs M k)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a)

include Q ha in
set_option maxHeartbeats 1500000 in
theorem FiniteMarking.periods (z : TorusSpace E) :
    Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit := by
  let _ := U.lattice
  have act (a : 𝓞 E) (w : TorusSpace E) : F (diagonal a w) = a • F w := by
    change U.u (Axis.linear e i (B.regular σ) hs (diagonal a w)) =
      a • U.u (Axis.linear e i (B.regular σ) hs w)
    rw [Axis.linear_action e i (B.regular σ) hs d σ ha,U.action]
  exact (Q.pairing.tests act Q.torsion).ker (Axis.linear e i (B.regular σ) hs)
    (fun w => U.ker _) z

include Q ha in
set_option maxHeartbeats 1600000 in
theorem FiniteMarking.initial (basis : Module.Basis Unit (𝓞 L) ((D).H0 (𝓞 L))) :
    Initial U e i hs M basis k :=
  ⟨Q.polarized,Q.periods ha,Q.inside,Q.pairing⟩

end Colmez.Vacuum.Poincare
