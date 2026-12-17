import ColmezArithmetic.SeparationExpansionLine
import ColmezArithmetic.SeparationExpansionOrigin

/-!
# Comparing the valuative lines from a number-field isomorphism

The coordinate of the algebraic isomorphism is retained explicitly.
There is no requirement on its value or its variation on an open.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat PointFn
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}

abbrev Comparison (D : PowerBase 1) (D' : PowerBase N) (m : D'.A.left ⟶ D.A.left) :=
  D'.L.mul ((D.L.pull m).pow (N^2)).inv

namespace FibreMap
variable {E : Type} [Field E] [CMType E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    (b : D.FibreMap X) (b' : D'.FibreMap Y)

def IdentitySquare (m : D'.A.left ⟶ D.A.left) : Prop :=
  ∃ g : Y.A.left ⟶ X.A.left, g ≫ b.π.left = b'.π.left ≫ m ∧
    ∀ z, atGeneric X.u.expMap z = atGeneric Y.u.expMap z ≫ g

variable {b b'} {j : D.I} {k : D'.I} {m : D'.A.left ⟶ D.A.left}
    {f : D'.I × (Fin (N^2) → D.I) → PointFn D'.A.left}

lemma IdentitySquare.points (h : b.IdentitySquare b' m) (z : TorusSpace E) :
    b.point z = b'.point z ≫ m := by
  obtain ⟨g,hg,he⟩ := h
  rw [point,point,he,Category.assoc,hg,Category.assoc]

namespace LocalFrame
variable (V : b.LocalFrame j) (W : b'.LocalFrame k)

include V W in
lemma comparison_inside (h : b.IdentitySquare b' m) :
    LandsIn (b'.point 0) ((Comparison D D' m).opens (k,fun _ => j)) := by
  apply landsIn_inf.mpr
  exact ⟨W.inside,(landsIn_iInf _).mpr fun _ => landsIn_preimage.mpr
    (by rw [← h.points]; exact V.inside)⟩

set_option maxHeartbeats 1100000 in
theorem tensor_frame (h : b.IdentitySquare b' m) (hf : (Comparison D D' m).IsFrame f) :
    ∃ (g : Y.A.left ⟶ X.A.left) (w : Y.I × (Fin (N^2) → X.I) → PointFn Y.A.left),
    (∀ z, atGeneric X.u.expMap z = atGeneric Y.u.expMap z ≫ g) ∧
    (Y.L.mul ((X.L.pull g).pow (N^2)).inv).IsFrame w ∧
    ∀ (B : CommRingCat) (p : Spec B ⟶ Y.A.left),
      LandsIn p (Y.L.opens W.i) → LandsIn (p ≫ b'.π.left) (D'.L.opens k) →
      LandsIn (p ≫ g) (X.L.opens V.i) → LandsIn ((p ≫ g) ≫ b.π.left) (D.L.opens j) →
      W.u (W.i,k) B p * f (k,fun _ => j) B (p ≫ b'.π.left) =
        w (W.i,fun _ => V.i) B p * V.u (V.i,j) B (p ≫ g) ^ (N^2) := by
  obtain ⟨g,hg,he⟩ := h
  have h₁ := Line.pull V.lift.1 g
  rw [← LineBundle.pull_comp,hg,LineBundle.pull_comp] at h₁
  have h₂ := Line.tensor h₁ (N^2)
  have h₃ := Line.pull_power hf b'.π.left
  obtain ⟨u,hu,hu'⟩ := Line.compose W.lift.1 h₃
  obtain ⟨w,hw,hw'⟩ := Line.compose hu (Line.inverse h₂)
  refine ⟨g,w,he,hw,fun B p hi hk hi' hj => ?_⟩
  let a : Fin (N^2) → X.I := fun _ => V.i
  let d : Fin (N^2) → D.I := fun _ => j
  have ha : LandsIn p (((X.L.pull g).pow (N^2)).opens a) :=
    (landsIn_iInf _).mpr fun _ => landsIn_preimage.mpr hi'
  have hd : LandsIn p ((((D.L.pull m).pull b'.π.left).pow (N^2)).opens d) := by
    apply (landsIn_iInf _).mpr
    intro l
    rw [Category.assoc,hg,← Category.assoc] at hj
    exact landsIn_preimage.mpr (landsIn_preimage.mpr hj)
  have hwu := hw' W.i d a B p hi hd ha
  have hur := hu' W.i k d B p hi (landsIn_preimage.mpr hk) hd
  have hv : IsUnit (V.u (V.i,j) B (p ≫ g) ^ (N^2)) :=
    (V.lift.1.2 (V.i,j) B (p ≫ g) (landsIn_inf.mpr ⟨hi',landsIn_preimage.mpr hj⟩)).pow _
  change W.u (W.i,k) B p * f (k,d) B (p ≫ b'.π.left) =
    w (W.i,a) B p * V.u (V.i,j) B (p ≫ g) ^ (N^2)
  rw [← hur,hwu]
  simp only [Prod.swap, a,d,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_assoc,Ring.inverse_mul_cancel _ hv,mul_one]

end LocalFrame
end FibreMap
end PowerBase
end Colmez.Vacuum
