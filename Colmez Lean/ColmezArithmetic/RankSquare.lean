import ColmezArithmetic.RankLevels
import New.Determinant.Chain.SquareLaw
import Lib.Weil.DualPair.KernelDecay

/-!
# The two paths through an exchange square

The finite square law gives an equality of tested sums. Expanding
each transposed lift in the point indicators and using separation by
the Petersson pairing gives an equality of vectors. The proportionality
factor may be zero. Only the finite group order on the left is inverted.
-/

noncomputable section

open New New.Space New.Exchange NumberField Matrix Fintype
open scoped InnerProductSpace

namespace Colmez.RankChain

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {u : m → ℤˣ}
    (S : Space E n s) (U : Space E m u)
    (𝔪 : Modulus E) (a b : ∀ (j : Type) [Fintype j], AutChar E)

/-- Linearity in the descent datum on the actual forms. -/
theorem transposed_sum (Q : MvPolynomial (InfinitePlace E × m × n) ℂ)
    (p : Matrix m n 𝔪.ResidueRing → ℂ) (kU : GInf E u → ℂ) (kS : GInf E s → ℂ)
    (x : U.Form kU) :
    modTransposedLift S U b Q p kU kS x =
      ∑ X, p X • modTransposedLift S U b Q (Pi.single X 1) kU kS x := by
  rw [modTransposedLift, modDatum_eq_sum]
  simp

variable {r : Type} [Fintype r] [DecidableEq r]
    {t : m ⊕ r → ℤˣ} {v : n ⊕ r → ℤˣ}
    (T : Space E (m ⊕ r) t) (V : Space E (n ⊕ r) v)
    (kS : GInf E s → ℂ) (kT : GInf E t → ℂ) (kU : GInf E u → ℂ) (kV : GInf E v → ℂ)
    (P : MvPolynomial (InfinitePlace E × (m ⊕ r) × m) ℂ)
    (Q : MvPolynomial (InfinitePlace E × (m ⊕ r) × (n ⊕ r)) ℂ)
    (P' : MvPolynomial (InfinitePlace E × (n ⊕ r) × n) ℂ)
    (Q' : MvPolynomial (InfinitePlace E × m × n) ℂ)

/-- The exchange statement of §5 with every finite descent datum,
including the recursively defined one. -/
theorem square_sum_on_forms {χ : MulChar 𝔪.ResidueRing ℂ} {c : ℂ}
    (hsq : ∀ (x : U.Form kU) (l : V.Form kV →ₗ[ℂ] ℂ),
      SquareLaw χ (swapFirstTwo : n ⊕ m ⊕ r ≃ m ⊕ n ⊕ r) c
        (fun X ↦ l (modTransposedLift V T b Q (Pi.single X.toCols₂ 1) kT kV
          (modLift U T a P (Pi.single X.toCols₁ 1) kU kT x)))
        (fun Y ↦ l (modLift S V a P' (Pi.single Y.toRows₂ 1) kS kV
          (modTransposedLift S U b Q' (Pi.single Y.toRows₁ 1) kU kS x))))
    (p : Matrix m n 𝔪.ResidueRing → ℂ) (x : U.Form kU) :
    (card (GL n 𝔪.ResidueRing) : ℂ) • modLift S V a P' (pointDatum 𝔪.ResidueRing) kS kV
        (modTransposedLift S U b Q' p kU kS x) =
      (c * card (GL (m ⊕ r) 𝔪.ResidueRing) : ℂ) •
        modTransposedLift V T b Q (nextDatum p) kT kV
          (modLift U T a P (pointDatum 𝔪.ResidueRing) kU kT x) := by
  apply ext_inner_left ℂ
  intro y
  have h := (hsq x (innerₛₗ ℂ y)).sum_eq_nextDatum p
  rw [transposed_sum S U 𝔪 b Q', transposed_sum V T 𝔪 b Q]
  simp only [inner_smul_right, map_sum, map_smul, inner_sum]
  simpa only [toRows₁_fromRows, toRows₂_fromRows, toCols₁_fromCols, toCols₂_fromCols] using! h

end Colmez.RankChain
