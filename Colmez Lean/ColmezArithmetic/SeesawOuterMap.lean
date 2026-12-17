import ColmezArithmetic.SeesawOuterScale

/-!
# Lifting a matrix of outer columns through an extra plane

Separate the linear map on the definite coordinates from its value
on the extra coordinate. After tensoring with the middle factor this
gives the correction matrix as a product through the isotropic frame.
-/
noncomputable section
open New New.Space New.Seesaw NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {R X Y : Type} [CommRing R] [Fintype X] [DecidableEq X]
    (F : ((X → R) × R) →ₗ[R] (Y → R))

def outerBasic : Matrix Y X R :=
  LinearMap.toMatrix' (F.comp (LinearMap.inl R (X → R) R))

def extraColumn : Matrix Y Unit R := Matrix.of fun i _ ↦ F (0,1) i

def extraRow (c : X → R) : Matrix Unit X R := Matrix.of fun _ j ↦ c j

theorem outerBasic_apply (i : Y) (j : X) :
    outerBasic F i j = F (Pi.single j 1,0) i := by
  rw [outerBasic,LinearMap.toMatrix'_apply]
  rfl

theorem outer_decompose (H : Matrix X X R) (c : X → R) :
    outerBasic F * H + extraColumn F * extraRow c =
      Matrix.of fun i j ↦ F (H.col j,c j) i := by
  refine Matrix.ext fun i j ↦ ?_
  have h : (outerBasic F * H) i j = F (H.col j,0) i := by
    change (outerBasic F *ᵥ H.col j) i = _
    rw [outerBasic,LinearMap.toMatrix'_mulVec]
    rfl
  rw [Matrix.add_apply,h,Matrix.mul_apply]
  have he : F (H.col j,c j) = F (H.col j,0) + c j • F (0,1) := by
    rw [← map_smul,← map_add]
    simp
  simp [extraColumn,extraRow,he,mul_comm]

section Marked
variable {E I J K L : Type} [Field E] [CMType E] [WeilData E]
    {N : ℕ} {S : Finset (FinPlace E)} {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (a : I) (b : K) (𝔪 : Modulus E) (D : Set K)
    (Φ : (((I ⊕ K) → 𝔸f E) × 𝔸f E) →ₗ[𝔸f E] (Y → 𝔸f E))

local notation "H" => markedUnitary hπ a b
local notation "U₀" => scaledNeighbour J hπ a b 𝔪 D
local notation "κ" => (outerScale S 𝔪 D : I ⊕ K → 𝔸f E)
local notation "c₀" => planeValue hπ a b
local notation "Z" => (1 : Matrix J J (𝔸f E))

def scaledEmbedding (S : Finset (FinPlace E)) : Matrix Y (I ⊕ K) (𝔸f E) :=
  outerBasic Φ * diagonal (star (outerScale S 𝔪 D : I ⊕ K → 𝔸f E))

theorem outer_tensor (M : Matrix J L (𝔸f E)) :
    (scaledEmbedding 𝔪 D Φ S ⊗ₖ Mᵀ) * (U₀).val.val +
      (extraColumn Φ ⊗ₖ Mᵀ) * (extraRow c₀ ⊗ₖ Z) =
      (Matrix.of fun i j ↦ Φ ((H).val.val.col j,c₀ j) i) ⊗ₖ Mᵀ := by
  rw [scaled_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,← add_kronecker,scaledEmbedding,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (diagonal κ),
    outerScale_cancel,Matrix.mul_one,outer_decompose]

theorem extra_supported {A : Type} (T : Matrix A (Unit × J) (𝔸f E)) :
    terminalIdem S • (T * (extraRow c₀ ⊗ₖ Z)) = T * (extraRow c₀ ⊗ₖ Z) := by
  rw [← Matrix.mul_smul]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  change terminalIdem S * (c₀ j.1 * Z i.2 j.2) = c₀ j.1 * Z i.2 j.2
  rw [← mul_assoc,plane_supported]

end Marked
end Colmez.Seesaw
