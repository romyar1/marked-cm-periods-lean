import ColmezArithmetic.TateHalfRescale
import ColmezArithmetic.SeparationVacuumTate

/-!
# The conjugate of the single marked point at every level

Both exponentials use their original algebraic models. A rescaling of
the target period coordinates is compensated by the associated change
of finite frame, including its integral unit.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K E : Type} [Field K] [Field E] [CMType E] [W : WeilData E]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    (C : GeometricFibreChart η M E)

theorem marked_half {N : ℕ} (hN : N ≠ 0) :
    markedExpMap (M := M) (σ := η) C.uniformization
        (halfPoint N (divisionGenerator E hN)) =
      markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (halfLabel E N)) := by
  rw [← real_halfLift,← generator_label hN]
  exact (markedTorsionPoint_apply C.uniformization C.lattice_eq _).symm

theorem marked_changed (V : WeilData E) {q : E} (hq : q ≠ 0) (a : (Ô E)ˣ)
    (he : V.α.val = algebraMap E (𝔸f E) q * W.α.val * a.val.val)
    {N : ℕ} (hN : N ≠ 0) :
    letI := W
    markedExpMap (M := M) (σ := η) C.uniformization
        (realImage (q⁻¹ • divisionLift V hN)) =
      markedTorsionPoint C.uniformization C.lattice_eq
        (torsionClass (a.val.val • halfLabel E N)) := by
  let := W
  rw [← rescaled_division V W hq a he hN]
  exact (markedTorsionPoint_apply C.uniformization C.lattice_eq _).symm

variable (ρ : ℂ ≃+* ℂ) [W' : WeilData (Fibre E ρ)] [ModuleObj (𝓞 E) M.group]
    (D : GeometricFibreChart (ρ.toRingHom.comp η) M (Fibre E ρ))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)

set_option maxHeartbeats 1100000 in
theorem conjugate_generator (V : WeilData (Fibre E ρ)) {q : E} (hq : q ≠ 0)
    (he : letI := W'
          (show 𝔸f E from V.α.val) = algebraMap E (𝔸f E) q * (show 𝔸f E from W'.α.val) *
      (existsUnique_conjugateTorsionUnit ρ C D hC hD).choose.val.val)
    {N : ℕ} (hN : N ≠ 0) :
    letI := W'
    (markedExpMap (M := M) (σ := ρ.toRingHom.comp η) D.uniformization
        (realImage ((show Fibre E ρ from q⁻¹) • divisionLift V hN))).left =
      specMap ρ.toRingHom ≫ (markedExpMap (M := M) (σ := η) C.uniformization
        (halfPoint N (divisionGenerator E hN))).left := by
  let := W'
  let a := (existsUnique_conjugateTorsionUnit ρ C D hC hD).choose
  have hq' : (show Fibre E ρ from q) ≠ 0 := hq
  rw [marked_half C hN,marked_changed D V hq' a he hN]
  exact ((existsUnique_conjugateTorsionUnit ρ C D hC hD).choose_spec.1 (halfLabel E N)).symm

end Colmez.Vacuum
