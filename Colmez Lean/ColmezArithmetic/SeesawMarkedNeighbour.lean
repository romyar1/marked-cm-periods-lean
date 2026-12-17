import ColmezArithmetic.SeesawPoleMatrix
import New.UpperBound.Seesaw.GluedLevel

/-!
# The rank-one unitary neighbor in marked coordinates

The formula for the axis and scale and the rank-one unitary test
are adapted from Axiom Math, New/UpperBound/Seesaw/NeighbourLattice.lean,
revision c578e9b1, Apache 2.0. The marked indices are arbitrary.
-/
noncomputable section
open New New.Space New.Weil New.stdLattice New.Seesaw NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

private theorem rankOne_unitary {R n : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {v : n → R} {A : R}
    (hv : star v ⬝ᵥ v = 1) (hA : star (1+A) * (1+A) = 1) :
    (1 + A • vecMulVec v (star v))ᴴ * (1 + A • vecMulVec v (star v)) = 1 := by
  let Q := vecMulVec v (star v)
  have hQ : Qᴴ = Q := by rw [show Q = _ from rfl,conjTranspose_vecMulVec,star_star]
  have hi : Q * Q = Q := by unfold Q; rw [vecMulVec_mul_vecMulVec,hv,one_smul]
  have hs : star A + A + star A * A = 0 := by grind [star_one]
  calc (1 + A • Q)ᴴ * (1 + A • Q)
    _ = 1 + (star A + A + star A * A) • Q := by
      simp [hQ,add_mul,mul_add,smul_smul,hi,add_smul,add_assoc,mul_comm]
    _ = 1 := by rw [hs,zero_smul,add_zero]

variable {E I J K : Type} [Field E] [CMType E] {N : ℕ} {S : Finset (FinPlace E)}
    {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)

local notation "j₀" => idem (S : Set (FinPlace E))

def axisScale (S : Finset (FinPlace E)) (π : (𝔸f E)ˣ) : 𝔸f E :=
  idem S * (π.val - 1) + star (idem S) * (star π⁻¹.val - 1)

include hπ in
theorem axisScale_norm : star (1 + axisScale S π) * (1 + axisScale S π) = 1 := by
  have h : (S : Set (FinPlace E)).IsConjDisjoint := Set.disjoint_left.mpr hπ.star_notMem
  have hj := idem_mul_star h
  have hk : star j₀ * star j₀ = star j₀ := by rw [← star_mul',idem_mul_self]
  have hh : star π.val * star π⁻¹.val = 1 := by rw [← star_mul',Units.mul_inv,star_one]
  simp only [axisScale,star_add,star_one,star_mul',star_sub,star_star]
  grind [idem_mul_self,Units.mul_inv]

variable [WeilData E] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (a : I) (b : K)

local notation "η" => (normNegOne (E := E) : 𝔸f E)

def markedAxis (S : Finset (FinPlace E)) : I ⊕ K → 𝔸f E :=
  Sum.elim (fun i ↦ if i = a then 1 else 0) (fun k ↦ if k = b then star (η * idem S) else 0)

include hπ in
theorem markedAxis_norm : star (markedAxis a b S) ⬝ᵥ markedAxis a b S = 1 := by
  have h : (S : Set (FinPlace E)).IsConjDisjoint := Set.disjoint_left.mpr hπ.star_notMem
  simp [markedAxis,dotProduct,Fintype.sum_sum_type,star_mul']
  grind [idem_mul_star h]

def markedUnitary : Gf E (I ⊕ K) :=
  U.of isUnit_one (1 + axisScale S π • vecMulVec (markedAxis a b S) (star (markedAxis a b S))) (by
    rw [mul_one]
    exact rankOne_unitary (markedAxis_norm hπ a b) (axisScale_norm hπ))

variable (J) [Fintype J] [DecidableEq J]

def markedNeighbour : Gf E (PairCells I J K) :=
  U.kroneckerHom (S := (1 : Matrix J J (𝔸f E))) (one_mul 1) (by simp)
    ((1 : Gf E J),markedUnitary hπ a b)

end Colmez.Seesaw
