import ColmezArithmetic.SeesawStringShift
import ColmezArithmetic.SeesawFrames

/-!
# Reading the two finite frames from rational matrices

A definite block and one isotropic column are tensored with the
inclusion of the middle definite coordinates. Both finite matrices
then have the same second factor, the transpose of the compact rows.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw New.Space.Splitting NumberField Matrix Prod
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J X Y P : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype P] [DecidableEq P]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : X → ℤˣ} {V : Space E I ε} {W : Space E J η}
    {U : Space E X ζ} {N : E} {n : ℕ} (B : Grading W N Y n)
    (D : (W.hom V).Splitting ((stdSpace E Y).hom U) P)

set_option maxHeartbeats 950000 in
theorem rational_middle (M : Matrix I X E)
    (h : D.i = M ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl)) :
    midFrame D = (V.xFin⁻¹.val * M.map (algebraMap E (𝔸f E)) * U.xFin.val) ⊗ₖ (compactRows B)ᵀ := by
  simp [midFrame,iAdelic,Space.ratMap,h,Space.hom,compactRows,← RingHom.coe_snd,
    ← RingHom.coe_comp,inclMatrix,xFin,toAdele,← map_inv,← submatrix_map,Matrix.mul_assoc,
    map_kronecker,← mul_kronecker_mul,transpose_map,transpose_mul]

set_option maxHeartbeats 950000 in
theorem rational_plane (v : Matrix I Unit E) (C : Matrix P (Unit × Y) E)
    (h : D.k * C = v ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl)) :
    nullFrame D * C.map (algebraMap E (𝔸f E)) =
      (V.xFin⁻¹.val * v.map (algebraMap E (𝔸f E))) ⊗ₖ (compactRows B)ᵀ := by
  have ha : nullFrame D = (W.hom V).xFin⁻¹.val * D.k.map (algebraMap E (𝔸f E)) := by
    simp [nullFrame,kAdelic,← RingHom.coe_snd,← RingHom.coe_comp,xFin,toAdele,← map_inv]
  rw [ha,Matrix.mul_assoc,← Matrix.map_mul,h]
  simp [Space.hom,compactRows,-RingHom.coe_snd,inclMatrix,xFin,← map_inv,← submatrix_map,
    map_kronecker,← mul_kronecker_mul,transpose_map,transpose_mul]

end Colmez.Seesaw
