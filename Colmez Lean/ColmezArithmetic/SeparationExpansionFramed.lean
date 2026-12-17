import ColmezArithmetic.SeparationExpansionPolarized

/-!
# Power models without a chosen section at each level

The marked period axes are conditions on the original charts only.
On each level the model has a rigidified line and one division point.
The sections of the power lines will be obtained by pullback.
-/

noncomputable section
open New New.Arakelov New.Space New.Variety NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))


def PeriodChart {I : Type} (e : InfinitePlace E ≃ I) (i : I → Fin n) (s : I → ℂ) : Prop :=
  ∃ (u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.A)) (Λ : Submodule ℤ (Fin n → ℂ)),
    IsPeriodDatumOn B.A B.z σ u Λ (Matrix.diagonal (B.t σ)) (B.κ σ) ∧
    ∀ (j : I) (z : ℂ), (C.e (scaled e s (z • Pi.single j 1))).left =
      (u (z • (Matrix.diagonal (B.t σ)).mulVec (Pi.single (i j) 1))).left

structure Framed (N : ℕ) (hN : N ≠ 0) where
  D : PowerBase N
  X : PullbackModel E N D.Sections D.J
  Y : PullbackModel (Fibre E ρ) N D.Sections D.J
  b : D.FibreMap X
  b' : D.FibreMap Y
  fields : b'.embedding = (ρ : ℂ →+* ℂ).comp b.embedding
  lattice : X.u.lattice = realLattice E Unit
  lattice' : Y.u.lattice = realLattice (Fibre E ρ) Unit
  j : D.I
  V : b.LocalFrame j
  V' : b'.LocalFrame j
  rigid : V.factor 0 = 1
  rigid' : V'.factor 0 = 1
  κ : L →+* D.k
  p : (Over.map (specMap κ ≫ genericBase L)).obj D.A ⟶ B.A
  change : IsGroupBaseChange (R := ℤ) (specMap κ ≫ genericBase L) p
  symmetric : (show Pic D.A.left from H.bundle.picClass.pull p.left).ParallelogramLaw
  power : D.L.picClass = (H.bundle.picClass.pull p.left).pull ((2 * N) • 𝟙 D.A).left
  uniform : ∀ z, b.point z ≫ p.left = (C.e z).left
  uniform' : ∀ z, b'.point z ≫ p.left = (C'.e z).left
  [action : ModuleObj (𝓞 E) D.A]
  act : b.IntegralAction (fun a : 𝓞 E => a • 𝟙 D.A)
  act' : b'.IntegralAction (fun a : 𝓞 E => a • 𝟙 D.A)
  rosati : ∀ (a : 𝓞 E) (x y : D.A ⟶ D.A),
    (show Pic D.A.left from H.bundle.picClass.pull p.left).pairing (a • x) y =
      (show Pic D.A.left from H.bundle.picClass.pull p.left).pairing x (star a • y)
  point : ∃ z : D.Points, b.ReadsGenerator hN z ∧ b'.ReadsGenerator hN z

attribute [local instance] Framed.action

namespace Framed
variable {B C ρ C'} {N : ℕ} {hN : N ≠ 0}
    (Z : C.Framed B ρ C' 1 one_ne_zero) (W : C.Framed B ρ C' N hN)

def Reads (q : W.D.Sections) : Prop :=
  W.X.read q = C.read H.S ∘ multiplication E N ∧
  W.Y.read q = C'.read H.S ∘ multiplication (Fibre E ρ) N

def Extension : Prop :=
  ∃ f : Spec (of W.D.k) ⟶ Spec (of Z.D.k),
    f ≫ specMap Z.κ = specMap W.κ ∧ Z.b.Extends W.b f ∧ Z.b'.Extends W.b' f

variable {i : InfinitePlace E → Fin n} {s t : InfinitePlace E → ℂ}

set_option maxHeartbeats 1150000 in
def level (h : C.PeriodChart B (Equiv.refl _) i s)
    (h' : C'.PeriodChart B (places E ρ).symm i t)
    (q : W.D.Sections) (hq : W.Reads q) : C.Level B ρ C' i s t N hN where
  D := W.D
  X := W.X
  Y := W.Y
  b := W.b
  b' := W.b'
  r := q
  fields := W.fields
  lattice := W.lattice
  lattice' := W.lattice'
  pull := hq.1
  pull' := hq.2
  j := W.j
  V := W.V
  V' := W.V'
  rigid := W.rigid
  rigid' := W.rigid'
  κ := W.κ
  p := W.p
  change := W.change
  axes := by
    obtain ⟨u,Λ,hu,he⟩ := h
    refine ⟨u,Λ,hu,fun j z => ?_⟩
    rw [PowerBase.FibreMap.ray,W.uniform,he]
  axes' := by
    obtain ⟨u,Λ,hu,he⟩ := h'
    refine ⟨u,Λ,hu,fun j z => ?_⟩
    rw [PowerBase.FibreMap.ray,W.uniform',he]
  m := fun a => a • 𝟙 W.D.A
  act := W.act
  act' := W.act'
  point := W.point

end Framed
end IntegralSection.Chart
end Colmez.Vacuum
