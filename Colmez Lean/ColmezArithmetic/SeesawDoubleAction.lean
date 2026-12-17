import New.UpperBound.Seesaw.EdgePairEvaluation
import ColmezArithmetic.RankStringAction
import ColmezArithmetic.SeesawFiniteProjection

/-!
# The finite projection of a consecutive pair is equivariant

The rational zero-term theorem for the pair already compares all
three characters. A finite element commutes with inserting the
adapted real vacuum, and it fixes the translation by the strings.
-/
noncomputable section
open New New.Space New.Seesaw New.Grading New.WeilData NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K X Y Z T Q : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : K → ℤˣ}
    {V : Space E I ε} {W : Space E J η} {U : Space E K ζ} {N : E} {p q r : ℕ}
    {A : Grading V N X p} {B : Grading W N Y q} {C : Grading U N Z r}
    (D : DoubleLiftData T Q A B C)

def doubleProjection := translatedProjection D.splitting (stringShift A B C)

set_option maxHeartbeats 1400000 in
theorem double_intertwines (a b : AutChar E) (g : Gf E X) (h : Gf E Y) (k : Gf E Z)
    (t : Gf E T) (hk : D.embX (1,k) = (1,t)) :
    TripleIntertwines (doubleProjection D) a b
      (A.inclXFin g) (B.inclXFin h) (C.inclXFin k) g h t := by
  intro f _
  unfold doubleProjection
  let F := W.hom (flipSum V U)
  let L := tripleWeil (V := V) (V' := W) (V'' := U) a b
    ((1,A.inclXFin g),(1,B.inclXFin h),1,C.inclXFin k)
  let ρ := jointElement ε η ζ (A.inclXFin g) (B.inclXFin h) (C.inclXFin k)
  have hc (v y) : L (F.integrated v y) = F.integrated v (L y) := by
    simp [L,F,tripleWeil,omega_integrated,G.onHom_eq,G.sum,G.neg,← Pi.one_def,
      MulEquiv.prodCongr,Prod.mk_one_one]
  have hτ := F.omega_finHeisenbergOp ρ (stringShift A B C) f
  rw [show ρ.2 *ᵥ stringShift A B C = stringShift A B C from finite_string_fixed A B C g h k] at hτ
  have he : F.finHeisenbergOp (stringShift A B C) (L f) =
      L (F.finHeisenbergOp (stringShift A B C) f) := by
    rw [show L f = jointCharacter ε η ζ a b (A.inclXFin g) (B.inclXFin h) (C.inclXFin k) •
      F.ω ρ f from rfl,map_smul,← hτ]
    rfl
  have hz := D.zeroTerm_splitting_tripleWeil a b (1,g) (1,h) (1,k)
  rw [inclX_inr,inclX_inr,inclX_inr,hk] at hz
  simp only [translatedProjection,finiteProjection,adaptedProjection,insertZero,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply]
  rw [he,← hc]
  exact hz _

end Colmez.Seesaw
