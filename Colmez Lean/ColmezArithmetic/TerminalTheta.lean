import ColmezArithmetic.TerminalSchrodinger
import ColmezArithmetic.TerminalKernelMotion
import ColmezArithmetic.TerminalReindex

/-!
# Covariance of the actual theta lift

The residue function is placed on the local matrix factor in the
Schrödinger model. Both rank twists of the common character have even
rank. The finite Weil identity and kernel equivariance give the lift
law in arbitrary adapted bases.
-/

noncomputable section
open New New.Space New.IsSplitLevel New.Exchange New.Seesaw NumberField Matrix Subgroup
open scoped Classical
namespace Colmez.Terminal

variable {E n m R S : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [Fintype m] [Fintype R] [Fintype S]
    [DecidableEq n] [DecidableEq m] [DecidableEq R] [DecidableEq S]
    {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    (i : n ⊕ Unit ≃ R) (k : m ⊕ Unit ≃ S) (g : Gf E R) (h : Gf E S)
    {κ : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E R)} [IsLevel K]


variable (A : Kernel R S κ e e' K ((stdSpace E R).hom (stdSpace E S)).finitePart)
    (d : ((stdSpace E R).hom (stdSpace E S)).finitePart)

def thetaLiftAt (P : Finset (FinPlace E)) [Λ' : IsSplitLevel P N] :
    (Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] AlgForm R κ e →ₗ[ℂ] AlgForm S κ e' :=
  A.lift ∘ₗ A.ω (g,h) ∘ₗ LinearMap.applyₗ d ∘ₗ Λ'.edgeOp ∘ₗ relabel i k

set_option maxHeartbeats 900000 in
theorem edge_motion (μ : AutChar E) (hr : 2 ∣ Fintype.card R) (hs : 2 ∣ Fintype.card S)
    (u : GL (n ⊕ Unit) (LocProd P)) (v : GL (m ⊕ Unit) (LocProd P))
    (f : Matrix (m ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ) :
    pairWeilFinite (stdSpace E R) (stdSpace E S) (rankTwist μ R) (rankTwist μ S)
      (Λ.terminalEmbed (reindexGL i u),Λ.terminalEmbed (reindexGL k v))
      (Λ.edgeOp (relabel i k (Λ.liftFn f)) d) =
    ((edgeChar μ.baseChange (Fintype.card (n ⊕ Unit)) v : ℂ) /
      (edgeChar μ.baseChange (Fintype.card (m ⊕ Unit)) u : ℂ)) •
    Λ.edgeOp (relabel i k (fun T : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) =>
      Λ.liftFn f (v⁻¹.val * T * u.val))) d := by
  rw [relabel_action,relabel_integral,pairWeilFinite_edgeOp,
    spaceChar_rankTwist hr,spaceChar_rankTwist hs,relabel_char,relabel_char,
    Fintype.card_congr i,Fintype.card_congr k]
  simp only [Units.smul_def,Units.val_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 850000 in
theorem theta_covariant (μ : AutChar E) (hr : 2 ∣ Fintype.card R) (hs : 2 ∣ Fintype.card S)
    (ha : A.ω = pairWeilFinite (stdSpace E R) (stdSpace E S) (rankTwist μ R) (rankTwist μ S)) :
    Covariant (formRep i g κ e P) (formRep k h κ e' P) (thetaLiftAt i k g h A d P) μ.baseChange := by
  rintro u v _ ⟨f,rfl⟩ φ
  apply kernel_motion i k g h A u v (Λ.edgeOp (relabel i k (Λ.liftFn f)) d)
    (Λ.edgeOp (relabel i k (fun T : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) =>
      Λ.liftFn f (v⁻¹.val * T * u.val))) d)
  rw [ha]
  exact edge_motion i k d μ hr hs u v f

end Colmez.Terminal
