import ColmezArithmetic.TerminalMotion

/-!
# The complementary moves of a marked pair

The two diagonal moves adapt lines 683–704 of Axiom Math,
New/UpperBound/Divisibility/ValuationAtLevel.lean, revision c578e9b1,
Apache 2.0. The middle change of basis is retained on each side.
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
    {K : Subgroup (Gf E R)} [IsLevel K]
variable [WeilData E] (A : Kernel R T κ e e' K ((stdSpace E R).hom (stdSpace E T)).finitePart)
    (d : ((stdSpace E R).hom (stdSpace E T)).finitePart)

variable (S : Finset (FinPlace E)) (μ : AutChar E)
    (hr : 2 ∣ Fintype.card R) (ht : 2 ∣ Fintype.card T)
    (ha : A.ω = pairWeilFinite (stdSpace E R) (stdSpace E T) (rankTwist μ R) (rankTwist μ T))

local notation "g₀" => basis (P := P) i S
local notation "g₁" => basis (P := P) k S

include hr ht ha in
set_option maxHeartbeats 950000 in
theorem column_move (y : m ⊕ Unit → P → ZMod N) (φ : AlgForm R κ e) :
    bareLift i k A d P (fun M => Λ.lastColDatum y (M * (Λ.diagN n S).val)) φ =
      (edgeChar μ.baseChange (Fintype.card (m ⊕ Unit)) (Λ.diagN n S) : ℂ) •
        algFormRep κ e' g₁⁻¹ (thetaLiftAt i k g₀ g₁ A d P (Λ.lastColDatum y) φ) := by
  let f := fun M : Matrix (m ⊕ Unit) (n ⊕ Unit) (P → ZMod N) =>
    if Mᵀ (.inr ()) = y then (1 : ℂ) else 0
  have hm := move i k g₀ g₁ A d μ hr ht ha (Λ.diagN n S) 1 f φ
  simpa [lastColDatum,f,basis] using hm

include hr ht ha in
set_option maxHeartbeats 950000 in
theorem character_move (y : n ⊕ Unit → P → ZMod N) (φ : AlgForm R κ e) :
    bareLift i k A d P (fun M => Λ.charDatum y ((Λ.diagN m (P \ S)).val * M)) φ =
      (edgeChar μ.baseChange (Fintype.card (n ⊕ Unit)) (Λ.diagN m (P \ S)) : ℂ) •
        algFormRep κ e' (localPoint k g₁ Λ.diagNInv) (thetaLiftAt i k g₀ g₁ A d P
          (Λ.charDatum y) (algFormRep κ e g₀ φ)) := by
  let f := fun M : Matrix (m ⊕ Unit) (n ⊕ Unit) (P → ZMod N) => psiN (M (.inr ()) ⬝ᵥ y)
  have hm := move i k g₀ g₁ A d μ hr ht ha 1 (Λ.diagN m (P \ S))⁻¹ f φ
  rw [← basis_complement]
  simpa [charDatum,f,basis] using hm

end Colmez.Terminal
