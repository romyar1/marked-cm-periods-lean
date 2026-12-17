import ColmezArithmetic.RankRegroup
import Colmez.SeesawCoefficients

/-!
# Multilinearity of the regrouped pair chain

A finite expansion in each consecutive pair gives one term per tuple
of local indices. The product of the common pair scalars stays outside
the coefficient sum. Clearing a common denominator then bounds every
conjugate of the global coefficients independently of those scalars.
-/
noncomputable section
open New New.TensorChain Finset Colmez.Seesaw
open scoped Classical TensorProduct
namespace Colmez.RankChain
variable (S : ℕ → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]

abbrev Joint (i : ℕ) := S (2*i) ⊗[ℂ] S (2*i+1)

def combinePairs (p : ℕ) : TensorChain (Joint S) p →ₗ[ℂ] TensorChain S (2*p) :=
  TensorChain.lift (M := fun j ↦ ↥(TensorChain S (2*j))) (S := Joint S)
    (fun j ↦ TensorChain.liftInPairs (M := fun i ↦ ↥(TensorChain S i))
      (fun i ↦ TensorProduct.mk ℂ (S i) (TensorChain S i)) j) (1 : ℂ) p

theorem combinePairs_pure (p : ℕ) (v : ∀ j, Joint S j) :
    combinePairs S p (TensorChain.pure v p) = TensorChain.ofPairs (S := S) v p := by
  exact TensorChain.lift_pure (S := Joint S) (M := fun j ↦ ↥(TensorChain S (2*j)))
    (fun j ↦ TensorChain.liftInPairs (M := fun i ↦ ↥(TensorChain S i))
      (fun i ↦ TensorProduct.mk ℂ (S i) (TensorChain S i)) j) v (1 : ℂ) p

variable {V T : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [∀ j, Fintype (T j)] {p : ℕ}

private theorem pure_expansion (v : ∀ j, V j) (f : ∀ j, T j → V j)
    (F : (∀ i : Fin p, T i) → ∀ j, V j) (hf : ∀ t (i : Fin p), F t i = f i (t i))
    (c : Fin p → ℂ) (a : ∀ i : Fin p, T i → ℂ)
    (h : ∀ i : Fin p, v i = c i • ∑ x, a i x • f i x) :
    TensorChain.pure v p =
      (∏ i, c i) • ∑ t : ∀ i : Fin p, T i, (∏ i, a i (t i)) • TensorChain.pure (F t) p := by
  let u (j : ℕ) : ℂ := if hj : j < p then c ⟨j,hj⟩ else 0
  let w (j : ℕ) (x : T j) : V j := if hj : j < p then a ⟨j,hj⟩ x • f j x else 0
  let b (t : ∀ i : Fin p, T i) (j : ℕ) : ℂ :=
    if hj : j < p then a ⟨j,hj⟩ (t ⟨j,hj⟩) else 0
  let W (t : ∀ i : Fin p, T i) (j : ℕ) : V j := b t j • F t j
  have hv (j : ℕ) (hj : j < p) : v j = u j • ∑ x, w j x := by
    simpa [u,w,hj] using h ⟨j,hj⟩
  have hw (t : ∀ i : Fin p, T i) (i : Fin p) : W t i = w i (t i) := by
    simp [W,w,b,hf t i]
  have hu : (∏ j ∈ range p, u j) = ∏ i, c i := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [u]
  rw [TensorChain.pure_smul (fun j ↦ ∑ x, w j x) u p hv, hu, TensorChain.pure_sum w W hw]
  refine congrArg ((∏ i, c i) • ·) (sum_congr rfl fun t _ ↦ ?_)
  rw [TensorChain.pure_smul (F t) (b t) p (g := W t) (fun _ _ ↦ rfl),
    ← Fin.prod_univ_eq_prod_range]
  simp [b]

theorem regroup_expansion {n : ℕ} (e : 2*p = n) {U : Type}
    (d : U → ∀ j, Joint S j) (f : ∀ j, T j → Joint S j)
    (F : (∀ i : Fin p, T i) → ∀ j, Joint S j) (hf : ∀ t (i : Fin p), F t i = f i (t i))
    (c : Fin p → ℂ) (a : ∀ i : Fin p, T i → ℂ) (u : U)
    (h : ∀ i : Fin p, d u i = c i • ∑ x, a i x • f i x) :
    regroup (S := S) d e u = (∏ i, c i) •
      ∑ t : ∀ i : Fin p, T i, (∏ i, a i (t i)) • regroup (S := S) F e t := by
  subst n
  have he := congrArg (combinePairs S p) (pure_expansion (d u) f F hf c a h)
  simp only [map_smul,map_sum,combinePairs_pure] at he
  exact he

end Colmez.RankChain
