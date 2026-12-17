import Mathlib.Analysis.Matrix.PosDef

/-!
# Section 11.1. Evaluation at finitely many points and the Gram determinant

The points form an arbitrary type, so no finiteness of the adelic quotient is
used in extracting a separating set. Conjugation on the field of definition
is explicit since a varying embedding need not commute with it.
-/

noncomputable section

namespace Colmez

open Matrix Module Submodule
open scoped Matrix ComplexOrder

section Selection

variable {K X W I : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Evaluation on at most `dim P` points detects zero in a space of functions. -/
theorem exists_detecting_points (P : Submodule K (X → W)) [FiniteDimensional K P] :
    ∃ S : Finset X, S.card ≤ finrank K P ∧
      ∀ f ∈ P, (∀ x ∈ S, f x = 0) → f = 0 := by
  classical
  by_cases h : P = ⊥
  · exact ⟨∅, by simp, fun f hf _ => by simpa [h] using hf⟩
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
  let ev : (X → W) →ₗ[K] W := LinearMap.proj x
  let Q := P ⊓ LinearMap.ker ev
  have hQP : Q < P := lt_of_le_not_ge inf_le_left fun hp => hx ((hp hf).2)
  have hd := Submodule.finrank_lt_finrank_of_lt hQP
  obtain ⟨S, hS, hzero⟩ := exists_detecting_points Q
  refine ⟨insert x S, (Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ hS).trans hd), ?_⟩
  intro g hg hvan
  exact hzero g ⟨hg, hvan x (Finset.mem_insert_self _ _)⟩
    fun y hy => hvan y (Finset.mem_insert_of_mem hy)
termination_by finrank K P

/-- The rows are indexed by a point and a coordinate in its value space. -/
def evaluationMatrix {J : Type*} (y : I → X → J → K) (S : Finset X) :
    Matrix (↥S × J) I K := Matrix.of fun p i => y i p.1 p.2

/-- Stacking the values at at most as many points as columns preserves
independence. No dimension factor from the target occurs in this choice. -/
theorem exists_injective_evaluation {J : Type*} [Fintype I] {y : I → X → J → K}
    (hy : LinearIndependent K y) :
    ∃ S : Finset X, S.card ≤ Fintype.card I ∧
      Function.Injective (evaluationMatrix y S).mulVec := by
  let P := span K (Set.range y)
  have : FiniteDimensional K P := Module.Finite.span_of_finite K (Set.finite_range y)
  obtain ⟨S, hS, hzero⟩ := exists_detecting_points P
  refine ⟨S, hS.trans_eq (finrank_span_eq_card hy), Matrix.mulVec_injective_iff.mpr ?_⟩
  let ev : (X → J → K) →ₗ[K] (↥S × J → K) :=
    { toFun := fun f p => f p.1 p.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply hy.map_injOn ev
  intro f hf g hg heq
  apply sub_eq_zero.mp
  apply hzero _ (P.sub_mem hf hg)
  intro x hx
  funext j
  exact sub_eq_zero.mpr (congrFun heq (⟨x, hx⟩, j))

end Selection

section AlgebraicDeterminant

variable {K J I : Type*} [Field K] [Fintype J] [Fintype I] [DecidableEq I]

/-- The determinant in the field of definition, with `c` the chosen
complex conjugation on that field. -/
def evaluationDet (c : K →+* K) (G : Matrix J J K) (V : Matrix J I K) : K :=
  ((V.map c)ᵀ * G * V).det

/-- One can change representatives before calculating finite-place bounds.
The hypothesis is preservation of the weight form by the block action. -/
theorem evaluationDet_translate (c : K →+* K) (G U : Matrix J J K)
    (hU : (U.map c)ᵀ * G * U = G) (V : Matrix J I K) :
    evaluationDet c G (U * V) = evaluationDet c G V := by
  unfold evaluationDet
  rw [Matrix.map_mul, Matrix.transpose_mul, ← Matrix.mul_assoc _ U V,
    Matrix.mul_assoc _ _ G, Matrix.mul_assoc _ _ U, hU]

/-- Pairing at `σ` uses `τ = conjugation ∘ σ ∘ c` on the first factor. -/
theorem map_evaluationDet (c : K →+* K) (G : Matrix J J K) (V : Matrix J I K)
    (σ τ : K →+* ℂ) (hστ : ∀ a, σ (c a) = star (τ a)) :
    σ (evaluationDet c G V) = ((V.map τ)ᴴ * G.map σ * V.map σ).det := by
  rw [evaluationDet, RingHom.map_det]
  change (((V.map c)ᵀ * G * V).map σ).det = _
  have h : (V.map c)ᵀ.map σ = (V.map τ)ᴴ := by
    ext i j
    exact hστ (V j i)
  rw [Matrix.map_mul, Matrix.map_mul, h]

/-- Positivity is needed only at the distinguished embedding. -/
theorem evaluationDet_ne_zero (c : K →+* K) (G : Matrix J J K) (V : Matrix J I K)
    (σ : K →+* ℂ) (hσ : ∀ a, σ (c a) = star (σ a)) (hG : (G.map σ).PosDef)
    (hV : Function.Injective (V.map σ).mulVec) :
    evaluationDet c G V ≠ 0 := by
  intro hd
  have h := (hG.conjTranspose_mul_mul_same hV).det_pos.ne'
  exact h (by rw [← map_evaluationDet c G V σ σ hσ, hd, map_zero])

/-- The selected evaluation points work for every form positive at the
distinguished embedding. -/
theorem exists_evaluationDet_ne_zero {X : Type*} (c : K →+* K)
    (σ : K →+* ℂ) (hσ : ∀ a, σ (c a) = star (σ a)) (y : I → X → J → K)
    (hy : LinearIndependent ℂ (fun i x j => σ (y i x j))) :
    ∃ S : Finset X, S.card ≤ Fintype.card I ∧
      ∀ G : Matrix (↥S × J) (↥S × J) K, (G.map σ).PosDef →
        evaluationDet c G (evaluationMatrix y S) ≠ 0 := by
  obtain ⟨S, hS, hinj⟩ := exists_injective_evaluation hy
  exact ⟨S, hS, fun G hG => evaluationDet_ne_zero c G _ σ hσ hG hinj⟩

end AlgebraicDeterminant

end Colmez
