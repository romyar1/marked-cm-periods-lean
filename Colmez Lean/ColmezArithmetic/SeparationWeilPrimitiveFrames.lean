import ColmezArithmetic.SeparationWeilModule
import ColmezArithmetic.SeparationWeilFiniteFrames

/-!
# Primitive theta sections on the actual stage

One integral section that survives on every closed fibre supplies the
basis of the direct image. The chosen basis vector is the section itself.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry CommRingCat Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Poincare
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

section
variable {J : Type} {N : LineBundle B.C.A.left J} {k : J}
    {s M B g σ₀ h}
    (Q : s.FinitePolarization M B g σ₀ h N k)
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    {v : (s.thetaLine M B (associated N)).H0 (𝓞 B.L)}
    (hv : SectionLine.Primitive v)

include Q marked hv in
set_option maxHeartbeats 1600000 in
theorem FinitePolarization.exists_basis :
    ∃ b : Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B (associated N)).H0 (𝓞 B.L)), b () = v := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  exact Poincare.FiniteMarking.basis Q (origin_axis marked) hv

def FinitePolarization.basis :
    Module.Basis Unit (𝓞 B.L) ((s.thetaLine M B (associated N)).H0 (𝓞 B.L)) :=
  (FinitePolarization.exists_basis Q marked hv).choose

include Q marked hv in
theorem FinitePolarization.basis_apply :
    FinitePolarization.basis Q marked hv () = v :=
  (FinitePolarization.exists_basis Q marked hv).choose_spec
end

set_option maxHeartbeats 1900000 in
structure PrimitiveFrames where
  marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y
  I : Type
  N : LineBundle B.C.A.left I
  v : (s.thetaLine M B (associated N)).H0 (𝓞 B.L)
  primitive : SectionLine.Primitive v
  k : I
  finite : s.FinitePolarization M B g σ₀ h N k
  division : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ
  degree :
    let basis := FinitePolarization.basis finite marked primitive
    let V := InitialPolarization.poincare (FinitePolarization.initial finite marked basis)
    let pol := PoincareMarking.polarization_at V
    let R := OriginMarking.signed (PoincareMarking.initial V) marked pol;
    -Arch.mean (fun σ =>
      (((division (liftEmbedding σ₀ σ)).tateMarking R marked).canonicalTransport R marked pol).normLog) =
      -(B.C.height / 2 + B.n / 4 * log (2 * π))

variable {s M B g σ₀ h} (V : s.PrimitiveFrames M B g σ₀ h)

set_option maxHeartbeats 1800000 in
def PrimitiveFrames.finiteFrames : s.FiniteFrames M B g σ₀ h where
  marked := V.marked
  I := V.I
  N := V.N
  basis := FinitePolarization.basis V.finite V.marked V.primitive
  k := V.k
  finite := V.finite
  division := V.division
  degree := V.degree

def PrimitiveFrames.principal : s.PrincipalFrames M B g σ₀ h := V.finiteFrames.principal

set_option maxHeartbeats 1800000 in
theorem PrimitiveFrames.principal_degree : V.principal.Degree := V.degree

theorem PrimitiveFrames.principal_control : V.principal.Control :=
  V.principal.control_of_degree V.principal_degree

theorem PrimitiveFrames.rigid : V.principal.RigidOpen := V.finiteFrames.rigid

theorem PrimitiveFrames.basis_apply : V.finiteFrames.basis () = V.v :=
  FinitePolarization.basis_apply V.finite V.marked V.primitive

end Colmez.ChosenBottom.Stage
