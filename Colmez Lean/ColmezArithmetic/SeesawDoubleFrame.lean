import New.UpperBound.Seesaw.EdgePairEvaluation
import ColmezArithmetic.SeesawRemovePlane

/-!
# Rational frame identities for the double lift
-/
noncomputable section
open New New.Space New.Seesaw New.Grading New.WeilData NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K X Y Z T Q : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : K → ℤˣ}
    {V : Space E I ε} {W : Space E J η} {U : Space E K ζ} {N : E} {p q r : ℕ}
    {A : Grading V N X p} {B : Grading W N Y q} {C : Grading U N Z r}
    (D : DoubleLiftData T Q A B C)

theorem double_middle :
    D.splitting.i = D.zeroPart.incl.submatrix id Sum.inr ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl) :=
  remove_middle B D.homZeroPart.splitting D.zeroPart.incl rfl

theorem double_plane :
    D.splitting.k * fromRows 0 (1 : Matrix (Q × Y) _ E) =
      D.zeroPart.incl.submatrix id (Sum.inl ∘ Sum.inr) ⊗ₖ inclMatrix E (B.indexEquiv ∘ Sum.inl) :=
  remove_plane B D.homZeroPart.splitting D.zeroPart.incl rfl

end Colmez.Seesaw
