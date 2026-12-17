import ColmezArithmetic.RectArch

/-!
# Support and products of tangent matrices

A diagonal pair of period systems changes the size of each individual
matrix entry but preserves its support. On a return trip the two period
scalars cancel, including for rectangular matrices.
-/

noncomputable section
namespace Colmez.Rect
open NumberField Matrix
open scoped Classical

variable {K : Type} [Field K] {n m : ℕ}

def linear (F : Matrix (Fin m) (Fin n) ℂ) : ((Fin n) → ℂ) →L[ℂ] ((Fin m) → ℂ) :=
  (Matrix.toLin' F).toContinuousLinearMap

theorem linear_entry (F : Matrix (Fin m) (Fin n) ℂ) (i : (Fin n)) (j : (Fin m)) :
    linear F (Pi.single i 1) j = F j i := by
  change (F *ᵥ Pi.single i 1) j = _
  rw [Matrix.mulVec_single_one]
  rfl

structure Reads (σ : K →+* ℂ) (a : (Fin n) → ℂ) (b : (Fin m) → ℂ)
    (T : ((Fin n) → K) →ₗ[K] ((Fin m) → K)) (F : ((Fin n) → ℂ) →L[ℂ] ((Fin m) → ℂ)) : Prop where
  source : ∀ i, a i ≠ 0
  target : ∀ j, b j ≠ 0
  entry : ∀ i j, b j * σ (T (Pi.single i 1) j) = F (Pi.single i 1) j * a i

variable {σ : K →+* ℂ} {a : (Fin n) → ℂ} {b : (Fin m) → ℂ}
    {T : ((Fin n) → K) →ₗ[K] ((Fin m) → K)} {F : ((Fin n) → ℂ) →L[ℂ] ((Fin m) → ℂ)}

theorem Reads.zero_iff (h : Reads σ a b T F) (i : (Fin n)) (j : (Fin m)) :
    T (Pi.single i 1) j = 0 ↔ F (Pi.single i 1) j = 0 := by
  have e := h.entry i j
  have he := congrArg (· = 0) e
  simpa only [mul_eq_zero,h.source i,h.target j,map_eq_zero,or_false,false_or] using
    Iff.of_eq he

theorem Reads.product (h : Reads σ a b T F)
    {U : ((Fin m) → K) →ₗ[K] ((Fin n) → K)} {G : ((Fin m) → ℂ) →L[ℂ] ((Fin n) → ℂ)}
    (h' : Reads σ b a U G) (i : (Fin n)) (j : (Fin m)) {x : K}
    (he : F (Pi.single i 1) j * G (Pi.single j 1) i = σ x) :
    T (Pi.single i 1) j * U (Pi.single j 1) i = x := by
  apply σ.injective
  rw [map_mul,← he]
  apply mul_left_cancel₀ (mul_ne_zero (h.target j) (h.source i))
  rw [mul_mul_mul_comm, h.entry, h'.entry]
  ring

theorem surjective_of_support (r : (Fin n) → (Fin m)) (hr : Function.Surjective r)
    (F : ((Fin n) → ℂ) →L[ℂ] ((Fin m) → ℂ))
    (h0 : ∀ i j, r i ≠ j → F (Pi.single i 1) j = 0)
    (h1 : ∀ i, F (Pi.single i 1) (r i) ≠ 0) :
    Function.Surjective F := by
  choose s hs using hr
  intro y
  refine ⟨∑ j : (Fin m), (y j / F (Pi.single (s j) 1) j) • Pi.single (s j) 1, ?_⟩
  funext i
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀]
    simpa only [hs] using h1 (s i)
  · intro j _ hj
    rw [map_smul,Pi.smul_apply,h0 (s j) i (by rwa [hs]),smul_zero]
  · simp

theorem Reads.surjective (h : Reads σ a b T F) (r : (Fin n) → (Fin m)) (hr : Function.Surjective r)
    (h0 : ∀ i j, r i ≠ j → T (Pi.single i 1) j = 0)
    (h1 : ∀ i, T (Pi.single i 1) (r i) ≠ 0) :
    Function.Surjective F :=
  surjective_of_support r hr F (fun i j hne => (h.zero_iff i j).mp (h0 i j hne))
    (fun i => mt (h.zero_iff i (r i)).mpr (h1 i))

end Colmez.Rect
