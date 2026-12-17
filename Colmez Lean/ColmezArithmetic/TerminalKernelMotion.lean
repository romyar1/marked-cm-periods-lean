import ColmezArithmetic.TerminalRepresentation
import Lib.Weil.CompactLift.ThetaKernelDefs

/-!
# Transport a kernel identity through the local change of bases

Translate the datum by the two lattice bases and conjugate the local
actions by the same elements. Kernel equivariance cancels both bases.
-/
noncomputable section
open New New.IsSplitLevel New.Space NumberField Matrix Subgroup
namespace Colmez.Terminal
variable {E n m R S : Type} [Field E] [CMType E]
    [Fintype n] [Fintype m] [Fintype R] [Fintype S]
    [DecidableEq n] [DecidableEq m] [DecidableEq R] [DecidableEq S]
    {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    (i : n ⊕ Unit ≃ R) (k : m ⊕ Unit ≃ S) (g : Gf E R) (h : Gf E S)
    {κ : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E R)} [IsLevel K] {D : Type} [AddCommGroup D] [Module ℂ D]
    (A : Kernel R S κ e e' K D)

omit [Fact N.Prime] in
theorem point_mul (u : GL (n ⊕ Unit) (LocProd P)) :
    localPoint i g u * g = g * Λ.terminalEmbed (reindexGL i u) :=
  inv_mul_cancel_right _ _

omit [Fact N.Prime] in
theorem kernel_motion (u : GL (n ⊕ Unit) (LocProd P)) (v : GL (m ⊕ Unit) (LocProd P))
    (F F' : D) (c : ℂ) (φ : AlgForm R κ e)
    (hF : A.ω (Λ.terminalEmbed (reindexGL i u),Λ.terminalEmbed (reindexGL k v)) F = c • F') :
    algFormRep κ e' (localPoint k h v) (A.lift (A.ω (g,h) F) φ) =
      c • A.lift (A.ω (g,h) F') (algFormRep κ e (localPoint i g u) φ) := by
  rw [← A.lift_equivariant (localPoint i g u), A.omega_omega, Prod.mk_mul_mk,
    point_mul,point_mul,← Prod.mk_mul_mk,← A.omega_omega,hF,map_smul,map_smul,
    LinearMap.smul_apply]

end Colmez.Terminal
