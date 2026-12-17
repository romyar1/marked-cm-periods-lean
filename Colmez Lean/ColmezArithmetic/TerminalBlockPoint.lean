import ColmezArithmetic.StageSingleGauge

/-!
# Evaluating at the final block

Embedding a point as a block preserves integrality above a prime.
After any scalar extension the image commutes with a diagonal matrix
which is the identity except on the complementary line.
-/
noncomputable section
open New New.Gf New.Space NumberField Matrix
open scoped Classical
namespace Colmez.Terminal

variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] (e : n ⊕ Unit ≃ R)

def insertBlock : Gf E n →* Gf E R :=
  (U.block (R := 𝔸f E) e).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f E))))

theorem insert_integral {p : ℕ} {g : Gf E n} (hg : g ∈ integralAbove n p) :
    insertBlock e g ∈ integralAbove R p := by
  intro w hw
  have entry (k : Gf E n) (hk : k ∈ integralAbove n p) (i j : R) :
      (insertBlock e k).atPlace w i j ∈ (LocInt w).toSubring := by
    have hi := (mem_intGL.mp (hk w hw)).1
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    change ((fromBlocks k.val.val 0 0 (1 : Matrix Unit Unit (𝔸f E))).submatrix e.symm e.symm
      (e i) (e j)) w ∈ _
    cases i <;> cases j <;> simp
    exact hi _ _
  refine mem_intGL.mpr ⟨entry g hg, ?_⟩
  rw [← map_inv, ← map_inv]
  exact entry g⁻¹ (inv_mem hg)

variable {F : Type} [Field F] (φ : 𝔸f E →+* F) (g : Gf E n) (z : Fˣ)

theorem insert_diagonal :
    Commute (GeneralLinearGroup.map φ (insertBlock e g).val)
      (diagGL fun r => if r = e (.inr ()) then z else 1) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Units.val_mul, coe_diagGL, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change φ ((fromBlocks g.val.val 0 0 (1 : Matrix Unit Unit (𝔸f E))).submatrix e.symm e.symm
    (e i) (e j)) * _ = _ * φ ((fromBlocks g.val.val 0 0
      (1 : Matrix Unit Unit (𝔸f E))).submatrix e.symm e.symm (e i) (e j))
  cases i <;> cases j <;> simp

end Colmez.Terminal
