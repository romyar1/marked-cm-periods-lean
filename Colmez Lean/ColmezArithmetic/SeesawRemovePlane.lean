import ColmezArithmetic.SeesawRationalFrame
import Lib.Weil.MixedModel.AdaptedSplitting

/-!
# Reading the rational frame after removing the hyperbolic planes

The second basis vector of a plane becomes a column of the final
isotropic frame. Its coefficients are obtained by the inclusion into
the second summand of the composed frame.
-/
noncomputable section
open New New.Exchange New.Space New.Space.Splitting New.Grading NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J X Y P Q : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : X → ℤˣ} {V : Space E I ε} {W : Space E J η}
    {U : Space E X ζ} {N : E} {n : ℕ} (B : Grading W N Y n)
    (D : (W.hom V).Splitting ((stdSpace E Y).hom (hyperbolicSum Q U)) P)
    (M : Matrix I ((Q ⊕ Q) ⊕ X) E)
    (hM : D.i = M ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl))

include hM in
theorem remove_middle :
    (D.comp ((removePlanes Q U).homTarget (stdSpace E Y))).i =
      M.submatrix id Sum.inr ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl) := by
  have hi : (removePlanes Q U).i = inclMatrix E Sum.inr := by
    simp [removePlanes,inclMatrix,← Matrix.ext_iff,Matrix.one_apply]
  simp [Splitting.comp,homTarget,hM,hi,← mul_kronecker_mul,mul_inclMatrix]

include hM in
theorem remove_plane :
    (D.comp ((removePlanes Q U).homTarget (stdSpace E Y))).k * fromRows 0 (1 : Matrix (Q × Y) _ E) =
      M.submatrix id (Sum.inl ∘ Sum.inr) ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl) := by
  have hk : (removePlanes Q U).k = inclMatrix E (Sum.inl ∘ Sum.inr) := by
    simp [removePlanes,inclMatrix,← Matrix.ext_iff,Matrix.one_apply]
  simp [Splitting.comp,homTarget,hM,hk,← mul_kronecker_mul,mul_inclMatrix]
  erw [fromCols_mul_fromRows]
  simp

end Colmez.Seesaw
