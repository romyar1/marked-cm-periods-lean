/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePeriodTorsion.lean, lines 129–201,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjLabels
import ColmezArithmetic.ConjChoose

/-!
# Calibrating the period ideal on all division points
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}

/-- Changing the finite generator by a local integral unit preserves the
period ideal and its archimedean vector. -/
def reframe (T : IdealPeriods M E η ρ) (b : (Ô E)ˣ) : IdealPeriods M E η ρ :=
  let u := b.map (Ô E).subtype.toMonoidHom
  { T with
    idele := T.idele * u
    periods := by
      intro z
      rw [T.periods]
      refine exists_congr fun x ↦ and_congr_left fun _ ↦ ?_
      change T.idele.inv * _ ∈ _ ↔ u.inv * T.idele.inv * _ ∈ _
      rw [mul_assoc]
      constructor
      · exact fun h ↦ (Ô E).mul_mem b.inv.property h
      · intro h
        let y := T.idele.inv * algebraMap E (𝔸f E) x
        have prod : u.val * (u.inv * y) ∈ Ô E := (Ô E).mul_mem b.val.property h
        have cancel : u.val * (u.inv * y) = y := u.mul_inv_cancel_left y
        rw [cancel] at prod
        exact prod }

/-- The two adelic labellings differ by exactly the change of generator. -/
theorem reframe_idealTorsion (T : IdealPeriods M E η ρ) (b : (Ô E)ˣ) (x : Unit → 𝔸f E) :
    (T.reframe b).idealTorsion (torsionClass x) = T.idealTorsion (torsionClass (b.val.val • x)) := by
  obtain ⟨y,hy⟩ := frameTorsionClass_surjective (g := (T.reframe b).idealFrame) (torsionClass x)
  have hy' : frameTorsionClass T.idealFrame y = torsionClass (b.val.val • x) := by
    apply torsionClass_eq_iff.mpr
    intro i
    have h := (torsionClass_eq_iff.mp hy) i
    change frameCoords (T.reframe b).idealFrame y i - x i ∈ Ô E at h
    change frameCoords T.idealFrame y i - b.val.val * x i ∈ Ô E
    rw [(T.reframe b).idealCoords] at h
    rw [T.idealCoords]
    change b.inv.val * T.idele.inv * _ - x i ∈ Ô E at h
    let u := b.map (Ô E).subtype.toMonoidHom
    have h' := (Ô E).mul_mem b.val.property h
    change u.val * (u.inv * T.idele.inv * _ - x i) ∈ _ at h'
    rw [mul_sub, mul_assoc] at h'
    have cancel (z : 𝔸f E) : u.val * (u.inv * z) = z := u.mul_inv_cancel_left z
    rwa [cancel] at h'
  rw [← hy,← hy',(T.reframe b).idealTorsion_apply,T.idealTorsion_apply]
  rfl

variable [WeilData E] {ι : K →+* ℂ}

def Calibrated (T : IdealPeriods M E η ρ)
    (C : GeometricFibreChart ι M E) : Prop :=
  ∀ x : Unit → 𝔸f E, specMap ρ.toRingHom ≫
    (markedTorsionPoint (M := M) C.uniformization C.lattice_eq (torsionClass x)).left =
      (T.idealTorsion (torsionClass x)).left

theorem exists_calibrated (C : GeometricFibreChart ι M E) (hC : C.IsCMMarked)
    (u : Uniformisation ((Over.pullback (complexBase (ρ.toRingHom.comp ι))).obj M.group)
      (InfinitePlace E → ℂ))
    (cm : ∀ (a : 𝓞 E) x, markedExpMap (M := M) u
      (fun i ↦ ρ (Φ i (a : E)) * x i) = a • markedExpMap u x) :
    ∃ T : IdealPeriods M E (ρ.toRingHom.comp ι) ρ, T.uniformisation = u ∧ T.Calibrated C := by
  obtain ⟨T,hT⟩ := exists_presentation u cm
  obtain ⟨a,ha,_⟩ := existsUnique_unit_of_conjugateTorsionLabelling ρ C hC
    T.idealTorsion T.idealTorsion_injective T.mem_idealTorsion_range
  refine ⟨T.reframe a,hT,fun x ↦ ?_⟩
  rw [reframe_idealTorsion]
  exact ha x

end Colmez.Vacuum.IdealPeriods
