import ColmezArithmetic.SeparationModelInversion
import ColmezArithmetic.SeparationModelLift

/-!
# From a theta system to a marked fibre

A local frame for the pulled-back line, a theta system and an
algebraic inversion lift suffice. The map of sections and the
compatible linear inversion on the arc are constructed here.
-/
noncomputable section
open New New.Variety New.LineBundle NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace Line
variable {R S : Type} [CommRing R] [CommRing S] {X : Over (Spec (of R))}
    {Y : Over (Spec (of S))} {I J : Type} {L : LineBundle X.left I} {M : LineBundle Y.left J}
    {π : Y.left ⟶ X.left} {u : J × I → PointFn Y.left}

theorem section_map (hu : (M.mul (L.pull π).inv).IsFrame u) :
    ∃ U : L.H0 R → M.H0 S, IsPullbackVia M L π U u := by
  choose r hr hmul _ using fun s : L.H0 R =>
    exists_section_mul (𝟙 Y.left) hu.1 ((isSection_val s).pull π) (h_fibre := by simp)
  simp only [Category.comp_id] at hmul
  exact ⟨fun s => ⟨r s,hr s⟩,hu,hmul⟩

end Line

namespace PowerBase
variable {N : ℕ} (D : PowerBase N) (E : Type) [Field E] [CMType E]
    {O : Type} [CommRing O] [ValuativeArc O]
    (A : Over (Spec (of O))) [IsAbelianScheme A]

structure Cover (j : D.I) where
  base : Spec (of O) ⟶ Spec (of D.k)
  π : (Over.map base).obj A ⟶ D.A
  change : IsGroupBaseChange (R := ℤ) base π
  I : Type
  L : LineBundle A.left I
  U : Uniformisation A (TorusSpace E)
  χ : TorusSpace E → ℂ
  θ : TorusSpace E → I → ℂ
  coords : HasThetaCoords U.lattice (atGeneric U.expMap) L
    (pullForm (multiplication E N) (fockForm _)) χ θ
  u : I × D.I → PointFn A.left
  frame : (L.mul (D.L.pull π.left).inv).IsFrame u
  i : I
  nonzero : θ 0 i ≠ 0
  inside : LandsIn (atGeneric U.expMap 0 ≫ π.left) (D.L.opens j)
  rigid : θ 0 i * u (i,j) (of ℂ) (atGeneric U.expMap 0) = 1

namespace Cover
variable {D E A} {j : D.I} (P : D.Cover E A j)
    (hJ : IsSectionLift D.L D.L (-𝟙 D.A).left D.J)

def sections : D.Sections → P.L.H0 O := (Line.section_map P.frame).choose

theorem lift : IsPullbackVia P.L D.L P.π.left P.sections P.u :=
  (Line.section_map P.frame).choose_spec

def model : PullbackModel E N D.Sections D.J where
  O := O
  A := A
  I := P.I
  L := P.L
  u := P.U
  χ := P.χ
  θ := P.θ
  coords := P.coords
  sectionOf := P.sections
  inversion := Line.conjugate (g := -𝟙 A)
    (by simpa using P.change.smul_id_comp (-1 : ℤ)) ⟨P.u,P.lift⟩ hJ

def fibre : D.FibreMap (P.model hJ) where
  base := P.base
  π := P.π
  change := P.change
  sections := ⟨P.u,P.lift⟩

def localFrame : (P.fibre hJ).LocalFrame j where
  u := P.u
  lift := P.lift
  i := P.i
  nonzero := P.nonzero
  inside := P.inside

lemma normalized : (P.localFrame hJ).factor 0 = 1 := P.rigid

end Cover
end PowerBase
end Colmez.Vacuum
