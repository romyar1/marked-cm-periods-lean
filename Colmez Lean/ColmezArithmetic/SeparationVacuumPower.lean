import ColmezArithmetic.SeparationVacuumPicard
import ColmezArithmetic.SeparationVacuumComparison

/-!
# Projective Galois comparison of algebraic sections suffices

For each power, compare all ordinary section germs in an algebraic
basis and compare the two projective actions above corresponding
division points. No normalization of the two translation lifts is
specified. The theta-group commutator produces the exact translates
in the original coordinates.
-/

noncomputable section
open New New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

attribute [local instance] PullbackModel.ring PullbackModel.arc PullbackModel.abelian

variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ} {R : Type 1} {J : Equiv.Perm R}

def arcTaylor (f : TorusSpace E → ℂ) (s : InfinitePlace E → ℂ) (v : TorusSpace E) :=
  taylorAtZero fun z : ℂ => f (fun i => s i.1 * (z * v i))

namespace PullbackModel

variable (X : PullbackModel E N R J) {E' : Type} [Field E'] [CMType E'] [WeilData E']
    (Y : PullbackModel E' N R J) (u : Unit → E) (u' : Unit → E')

/-- Only projective compatibility is needed. The two scalars can
vary independently with the chosen lifts. -/
def Projective : Prop :=
  ∀ (f : Module.End X.O (X.L.H0 X.O)) (g : Module.End Y.O (Y.L.H0 Y.O)),
    IsTranslationLift X.L (X.u.expMap (halfPoint N u)) f →
    IsTranslationLift Y.L (Y.u.expMap (halfPoint N u')) g →
    ∃ G : Equiv.Perm R, X.Represents G f ∧ Y.Represents G g

theorem joint_normalization (hx : X.Pulled) (hy : Y.Pulled) (hN : N ≠ 0)
    (hu : N • u ∈ idealLattice E Unit) (hu' : N • u' ∈ idealLattice E' Unit)
    (hp : X.Projective Y u u') (r : R) (f : TorusSpace E → ℂ) (g : TorusSpace E' → ℂ)
    (hf : X.read r = f ∘ multiplication E N)
    (hg : Y.read r = g ∘ multiplication E' N) :
    ∃ q : R, X.read q = ratShift (-u) f ∘ multiplication E N ∧
      Y.read q = ratShift (-u') g ∘ multiplication E' N := by
  obtain ⟨a,ha⟩ := X.lift_exists hx hN hu
  obtain ⟨b,hb⟩ := Y.lift_exists hy hN hu'
  obtain ⟨G,hG,hG'⟩ := hp a b ha hb
  exact ⟨normalized G J r,X.normalized_projective hN G u a ha hG r f hf,
    Y.normalized_projective hN G u' b hb hG' r g hg⟩

end PullbackModel

namespace IntegralSection.Chart
variable {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ)

theorem taylor_pull (u : Unit → E) (v : TorusSpace E) (N : ℕ) :
    C.taylor u s ((2 * (N : ℂ)) • v) =
      arcTaylor (ratShift (-u) (C.read H.S) ∘ multiplication E N) s v := by
  unfold taylor arcTaylor
  apply congrArg taylorAtZero
  funext z
  simp only [Function.comp_apply]
  apply congrArg (ratShift (-u) (C.read H.S))
  funext i
  change _ = (2 * N) • (s i.1 * (z * v i))
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
  ring

/-- A common collection of algebraic sections at each pullback
level, with their algebraic local expansions. Galois transport of
the two projective theta actions is required on matching torsion
points, prior to choosing any analytic scalar for a lift. -/
def ThetaLaw : Prop :=
  ∃ F G : Series E, FrameLaw ρ F G ∧
    ∀ N : ℕ, N ≠ 0 → ∃ (R : Type 1) (J : Equiv.Perm R)
      (X : PullbackModel E N R J) (Y : PullbackModel (Fibre E ρ) N R J) (r : R),
      X.Pulled ∧ Y.Pulled ∧
      X.read r = C.read H.S ∘ multiplication E N ∧
      Y.read r = C'.read H.S ∘ multiplication (Fibre E ρ) N ∧
      (∀ q : R, ∃ P : Series E, DefinedOver algebraics P ∧
        (∀ v : TorusSpace E, arcTaylor (X.read q) s v =
          line (fun w => v (w,())) (P * F ^ ((2 * N) ^ 2))) ∧
        (∀ v : TorusSpace E, arcTaylor (Y.read q) (t ∘ (places E ρ).symm)
            (v ∘ Prod.map (places E ρ).symm id) =
          line (fun w => v (w,())) (P.map (ρ : ℂ →+* ℂ) * G ^ ((2 * N) ^ 2)))) ∧
      (∀ (u : Unit → E) (u' : Unit → Fibre E ρ), N • u ∈ idealLattice E Unit →
        Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u' → X.Projective Y u u')

set_option maxHeartbeats 800000 in
theorem division_of_theta (h : C.ThetaLaw ρ C' s t) : C.DivisionLaw ρ C' s t := by
  obtain ⟨F,G,hFG,h⟩ := h
  refine ⟨F,G,hFG,fun N hN u hu => ?_⟩
  obtain ⟨R,J,X,Y,r,hx,hy,hr,hr',hP,hact⟩ := h N hN
  obtain ⟨u',ha⟩ := rational_approx (E := Fibre E ρ) (finiteImage (E := E) u) hN
  have hx₀ : N • finiteImage u ∈ stdLattice E Unit := by
    rw [← map_nsmul]
    exact hu
  have hu' : N • u' ∈ idealLattice (Fibre E ρ) Unit := ha.torsion hx₀
  obtain ⟨q,he,he'⟩ := X.joint_normalization Y u u' hx hy hN hu hu' (hact u u' hu ha)
    r _ _ hr hr'
  obtain ⟨P,hP,hf,hg⟩ := hP q
  refine ⟨u',P,ha,hP,fun v => ?_,fun v => ?_⟩
  · rw [C.taylor_pull, ← he, hf]
  · change C'.taylor u' (t ∘ (places E ρ).symm)
      ((2 * (N : ℂ)) • (v ∘ Prod.map (places E ρ).symm id)) = _
    rw [C'.taylor_pull, ← he', hg]

end IntegralSection.Chart
end Colmez.Vacuum
