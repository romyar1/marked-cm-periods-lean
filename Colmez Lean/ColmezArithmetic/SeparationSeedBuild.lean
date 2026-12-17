import ColmezArithmetic.SeparationSeedRead

/-!
# A level-one model from the two theta charts

The only variety over a number field here is the scalar extension
of the given Hodge model. Both theta charts use the same pullback
of the integral section and the same marked division point.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
  PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} (R : M.Extension)
    {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)] {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}

theorem fixed_change :
    letI : ModuleObj ℤ R.A := New.instModuleObjInt
    IsGroupBaseChange (R := ℤ) R.base R.p := by
  have h := integerChange R.change
  exact h

def Adjoint [ModuleObj (𝓞 E) R.A] : Prop :=
  ∀ (a : 𝓞 E) ⦃T : Over (Spec (of R.k))⦄ (x y : T ⟶ R.A),
    R.polarization.pairing (a • x) y = R.polarization.pairing x (star a • y)

variable {R} [action : ModuleObj (𝓞 E) R.A] {j : H.I}
    (P : R.Theta R.β C j) (Q : R.Theta ((ρ : ℂ →+* ℂ).comp R.β) C' j)
    (h : R.polarization.ParallelogramLaw) (hr : R.Adjoint)
    (hp : P.Action) (hq : Q.Action) (hm : C.MarkedDivision ρ C')

set_option maxHeartbeats 2000000 in
def pair : C.Framed B ρ C' 1 one_ne_zero where
  D := R.power h
  X := P.X h
  Y := Q.X h
  b := P.b h
  b' := Q.b h
  fields := by rw [Theta.embedding,Theta.embedding]
  lattice := P.lattice
  lattice' := Q.lattice
  j := j
  V := (P.cover h).localFrame (R.power_lift h)
  V' := (Q.cover h).localFrame (R.power_lift h)
  rigid := P.rigid
  rigid' := Q.rigid
  κ := R.κ
  p := R.p
  change := R.fixed_change
  symmetric := h
  power := R.power_class h
  uniform := P.uniform
  uniform' := Q.uniform
  action := action
  act := P.integral h hp
  act' := Q.integral h hq
  rosati := fun a x y => hr a x y
  point := ⟨R.z,P.generator h R.reads,Q.generator h (R.reads_conjugate hm)⟩

include h hr hp hq hm in
set_option maxHeartbeats 1500000 in
theorem framed_pair :
    ∃ Z : C.Framed B ρ C' 1 one_ne_zero, Z.Adjoint ∧ ∃ q, Z.Reads q :=
  ⟨pair P Q h hr hp hq hm,hr,R.sectionPull,P.read h,Q.read h⟩

end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
