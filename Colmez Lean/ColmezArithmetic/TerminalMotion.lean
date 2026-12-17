import ColmezArithmetic.TerminalProjection
import ColmezArithmetic.TerminalTheta

/-!
# Moving a split character out of a single theta lift

The diagonal factorization is adapted from Axiom Math,
New/UpperBound/Objects/Columns.lean, lines 415–419, revision c578e9b1,
Apache 2.0. The change of basis can use unrelated coordinate sets.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.Exchange NumberField Matrix Subgroup
open scoped Classical
namespace Colmez.Terminal
variable {E n m R T : Type} [Field E] [CMType E]
    [Fintype n] [Fintype m] [Fintype R] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq R] [DecidableEq T]
    {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    (i : n ⊕ Unit ≃ R) (k : m ⊕ Unit ≃ T) (g : Gf E R) (h : Gf E T)
    {κ : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E R)} [IsLevel K] {D : Type} [AddCommGroup D] [Module ℂ D]

theorem lift_shift (A : Kernel R T κ e e' K D) (u : Gf E R) (v : Gf E T)
    (F F' : D) (c : ℂ) (hc : c ≠ 0) (φ : AlgForm R κ e)
    (he : A.ω (u,v) F = c • F') :
    A.lift F' φ = c⁻¹ • algFormRep κ e' (v * h⁻¹)
      (A.lift (A.ω (g,h) F) (algFormRep κ e (g * u⁻¹) φ)) := by
  rw [← A.lift_equivariant (u * g⁻¹),A.omega_omega,Prod.mk_mul_mk,inv_mul_cancel_right,
    inv_mul_cancel_right,he,← mul_apply_eq_comp,← map_mul]
  simp [mul_assoc,LinearMap.smul_apply,hc]

theorem basis_complement (S : Finset (FinPlace E)) :
    (basis (P := P) i (P \ S))⁻¹ * (basis (P := P) i S)⁻¹ =
      localPoint i (basis (P := P) i S) (Λ.diagNInv (n := n)) := by
  have hd : Λ.diagN n P = Λ.diagN n (P \ S) * Λ.diagN n S := by
    simp +contextual [diagN, ← map_mul, Pi.mul_def]
  change _ = basis (P := P) i S * Λ.terminalEmbed (reindexGL i Λ.diagNInv) * _
  simp [diagNInv,hd,basis]

variable [WeilData E] (A : Kernel R T κ e e' K ((stdSpace E R).hom (stdSpace E T)).finitePart)
    (d : ((stdSpace E R).hom (stdSpace E T)).finitePart)

def bareLift (P : Finset (FinPlace E)) [Λ' : IsSplitLevel P N] :
    (Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] AlgForm R κ e →ₗ[ℂ] AlgForm T κ e' :=
  A.lift ∘ₗ LinearMap.applyₗ d ∘ₗ Λ'.edgeOp ∘ₗ relabel i k

set_option maxHeartbeats 1000000 in
theorem move (μ : AutChar E) (hr : 2 ∣ Fintype.card R) (ht : 2 ∣ Fintype.card T)
    (ha : A.ω = pairWeilFinite (stdSpace E R) (stdSpace E T) (rankTwist μ R) (rankTwist μ T))
    (u : GL (n ⊕ Unit) (LocProd P)) (v : GL (m ⊕ Unit) (LocProd P))
    (f : Matrix (m ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ) (φ : AlgForm R κ e) :
    bareLift i k A d P (fun M => Λ.liftFn f (v⁻¹.val * M * u.val)) φ =
      ((edgeChar μ.baseChange (Fintype.card (n ⊕ Unit)) v : ℂ) /
        (edgeChar μ.baseChange (Fintype.card (m ⊕ Unit)) u : ℂ))⁻¹ •
      algFormRep κ e' (Λ.terminalEmbed (reindexGL k v) * h⁻¹)
        (thetaLiftAt i k g h A d P (Λ.liftFn f)
          (algFormRep κ e (g * (Λ.terminalEmbed (reindexGL i u))⁻¹) φ)) := by
  have he := edge_motion i k d μ hr ht u v f
  rw [← ha] at he
  exact lift_shift g h A _ _ _ _ _ (div_ne_zero (Units.ne_zero _) (Units.ne_zero _)) φ he

end Colmez.Terminal
