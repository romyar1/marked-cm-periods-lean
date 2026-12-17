import ColmezArithmetic.RectSupport
import ColmezArithmetic.SeparationTracePair
import ColmezArithmetic.Polarization

/-!
# The two trace blocks in algebraic tangent coordinates

The return maps have inverse period factors. At the conjugated labels
the row is the adjoint of the original column and the column is the
adjoint of the original row.
-/

noncomputable section
open NumberField Matrix SharedLean.CM
open scoped Classical Matrix ComplexConjugate
namespace Colmez.Rect
variable {E B L : Type} [Field E] [NumberField E] [Field B] [NumberField B]
  [Field L] {n m : ℕ}

structure Block (r : Fin n → Fin m) (x : Fin n → L)
    (T : (Fin n → L) →ₗ[L] (Fin m → L)) (U : (Fin m → L) →ₗ[L] (Fin n → L)) : Prop where
  row : ∀ i j, r i ≠ j → T (Pi.single i 1) j = 0
  column : ∀ i j, r i ≠ j → U (Pi.single j 1) i = 0
  product : ∀ i, T (Pi.single i 1) (r i) * U (Pi.single (r i) 1) i = x i

variable {r : Fin n → Fin m} {x : Fin n → L} {σ : L →+* ℂ}
    {a : Fin n → ℂ} {b : Fin m → ℂ}
    {T : (Fin n → L) →ₗ[L] (Fin m → L)} {U : (Fin m → L) →ₗ[L] (Fin n → L)}
    {f : Matrix (Fin m) (Fin n) ℂ} {u : Matrix (Fin n) (Fin m) ℂ}

theorem block_of_reads (hf : Reads σ a b T (linear f)) (hu : Reads σ b a U (linear u))
    (hf₀ : ∀ i j, r i ≠ j → f j i = 0) (hu₀ : ∀ i j, r i ≠ j → u i j = 0)
    (hh : ∀ i, f (r i) i * u i (r i) = σ (x i)) : Block r x T U where
  row i j h := (hf.zero_iff i j).mpr ((linear_entry _ _ _).trans (hf₀ i j h))
  column i j h := (hu.zero_iff j i).mpr ((linear_entry _ _ _).trans (hu₀ i j h))
  product i := hf.product hu i (r i) (by rw [linear_entry,linear_entry,hh i])

theorem Block.surjective {F : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)}
    (h : Block r x T U) (hx : ∀ i, x i ≠ 0) (hr : Function.Surjective r)
    (hf : Reads σ a b T F) : Function.Surjective F :=
  hf.surjective r hr h.row (fun i => left_ne_zero_of_mul ((h.product i).symm ▸ hx i))

variable [NumberField L] [Algebra E B] {τ : Fin n → B →ₐ[ℚ] ℂ} {ν : Fin m → E →ₐ[ℚ] ℂ}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    {p : ℕ} {γ : B} (h : TraceColumn.Pair τ ν r Λ Δ p f u γ)
    {e : Fin n → B →ₐ[ℚ] L} (he : ∀ i z, τ i z = σ (e i z))

include h he in
theorem direct_block (hf : Reads σ a b T (linear f)) (hu : Reads σ b a U (linear u)) :
    Block r (fun i => e i γ) T U :=
  block_of_reads hf hu h.row_zero h.column_zero
    (fun i => (h.product i).trans (he i γ))

include h he in
theorem dual_block [IsCMField B]
    (hu : Reads σ a b T (linear uᴴ)) (hf : Reads σ b a U (linear fᴴ)) :
    Block r (fun i => dualLabel (e i) γ) T U := by
  refine block_of_reads hu hf ?_ ?_ ?_
  · intro i j hne
    rw [conjTranspose_apply,h.column_zero i j hne,star_zero]
  · intro i j hne
    rw [conjTranspose_apply,h.row_zero i j hne,star_zero]
  · intro i
    rw [conjTranspose_apply,conjTranspose_apply,← star_mul,h.product]
    change conj (τ i γ) = σ (e i (IsCMField.complexConj B γ))
    rw [he]
    exact (IsCMField.complexEmbedding_complexConj B (σ.comp (e i).toRingHom) γ).symm

end Colmez.Rect
