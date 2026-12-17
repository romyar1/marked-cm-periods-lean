/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePolarizer.lean, lines 248–256,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjLabels
import ColmezArithmetic.ConjCoordinates
import ColmezArithmetic.ConjFockTrace

/-!
# The trace polarizer gives the entire Fock alternating form
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1500000

variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}
variable (T : IdealPeriods M E η ρ) [V : WeilData (Fibre E ρ)] (c : Eˣ)

theorem matches_of_idele
    (hc : (show (𝔸f E)ˣ from V.α) = principalIdele c⁻¹ * T.idele) :
    T.MatchesIdeal c := by
  intro x
  rw [hc]
  change (T.idele.inv * algebraMap E _ c.val) * algebraMap E _ (show E from x) ∈ _ ↔
    T.idele.inv * algebraMap E (𝔸f E) (c.val * (show E from x)) ∈ _
  rw [map_mul,mul_assoc]

/-- The rational trace identity fixes the entire real alternating form, since
the integral period lattice spans the tangent space over the reals. -/
theorem fock_form {B : RealComplexForm (InfinitePlace E → ℂ)} {j : E}
    (hj : (show E from V.j) = j * star c.val * c.val)
    (trace : ∀ a b : E, B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) =
        (Algebra.trace ℚ E (j * star b * a) : ℝ)) :
    RealComplexForm.riemannForm (B.pullForm (T.fockCoordinates c).toContinuousLinearMap) =
      (fockForm (InfinitePlace (Fibre E ρ) × Unit)).riemannForm := by
  have axis (a : Unit → Fibre E ρ) : T.fockCoordinates c (realImage a) =
      T.periodVector (fun _ => c.val * (show E from a ())) :=
    funext (T.fockCoordinates_realImage c a)
  apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := realLattice (Fibre E ρ) Unit))
  intro x hx
  apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := realLattice (Fibre E ρ) Unit))
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_realLattice.mp hx
  obtain ⟨b,_,rfl⟩ := mem_realLattice.mp hy
  change B.riemannForm (T.fockCoordinates c (realImage a)) (T.fockCoordinates c (realImage b)) =
    (fockForm (InfinitePlace (Fibre E ρ) × Unit)).riemannForm (realImage a) (realImage b)
  rw [axis,axis,trace,fock_trace]
  let p : E := a ()
  let q : E := b ()
  change (Algebra.trace ℚ E (j * star (c.val*q) * (c.val*p)) : ℝ) =
    (Algebra.trace ℚ E ((show E from V.j) * star q * p) : ℝ)
  rw [hj, star_mul']
  ring_nf

end Colmez.Vacuum.IdealPeriods
