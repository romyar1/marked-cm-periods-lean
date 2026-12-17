import SharedLean.ScalarRelations
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear forms on a subspace of functions after scalar extension

The underlying set may be infinite. Extending scalars pointwise
still preserves the independence needed to extend any linear form
and to detect membership by separation.
-/
noncomputable section
open Module Finset
namespace SharedLean.ScalarRelations
variable {k K X : Type*} [Field k] [Field K] [Algebra k K]

def castValues (k K : Type*) [Field k] [Field K] [Algebra k K] :
    (X → k) →ₗ[k] (X → K) where
  toFun f x := algebraMap k K (f x)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp [Algebra.smul_def]

theorem extend_subspace {W : Submodule k (X → k)} (l : W →ₗ[k] K) :
    ∃ P : (X → K) →ₗ[K] K, ∀ f : W, P (castValues k K f.val) = l f := by
  apply extend (fun f : W => f.val) l
  intro s q h
  have hz : ∑ i ∈ s, q i • i = (0 : W) := by
    apply Subtype.ext
    change W.subtype (∑ i ∈ s, q i • i) = W.subtype 0
    rw [map_sum,map_zero]
    funext x
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact h x
  have e := congrArg l hz
  simpa only [map_sum,map_smul,map_zero,Algebra.smul_def] using e

theorem mem_of_annihilators (K : Type*) [Field K] [Algebra k K]
    (W : Submodule k (X → k)) (u : X → k)
    (h : ∀ P : (X → K) →ₗ[K] K, (∀ f ∈ W, P (castValues k K f) = 0) →
      P (castValues k K u) = 0) : u ∈ W := by
  by_contra hn
  have hu : W.mkQ u ≠ 0 := by simpa using hn
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one k hu
  let F := (Algebra.linearMap k K).comp (l.comp W.mkQ)
  obtain ⟨P,hP⟩ := extend_subspace (F.comp (⊤ : Submodule k (X → k)).subtype)
  have he (f : X → k) : P (castValues k K f) = algebraMap k K (l (W.mkQ f)) :=
    hP ⟨f,Submodule.mem_top⟩
  have h0 := h P (fun f hf => by
    have hq : W.mkQ f = 0 := by simpa using hf
    rw [he,hq,map_zero,map_zero])
  rw [he,hl,map_one] at h0
  exact one_ne_zero h0

end SharedLean.ScalarRelations
