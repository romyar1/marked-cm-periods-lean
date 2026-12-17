/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePeriodTorsion.lean, lines 24–128,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjPeriods

/-!
# All torsion labels of a conjugate period ideal
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
theorem marked_spec {K : Type} [Field K] {η : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) V) :
    (∀ z, markedExpMap (M := M) u z = 0 ↔ z ∈ u.lattice) ∧
      Function.Surjective (markedExpMap (M := M) u) :=
  (markedExpMapOfBaseChange_spec (M := M)
    (isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)) u).2

variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}

/-- The ordinary scalar adelic frame of the conjugate period ideal. -/
def idealFrame (T : IdealPeriods M E η ρ) : GL Unit (𝔸f E) :=
  Matrix.GeneralLinearGroup.scalar Unit T.idele

theorem idealCoords (T : IdealPeriods M E η ρ) (y : Unit → E) (i : Unit) :
    frameCoords T.idealFrame y i = T.idele.inv * algebraMap E (𝔸f E) (y i) := by
  cases i
  simp [idealFrame, frameCoords, ← map_inv, Matrix.GeneralLinearGroup.scalar, Matrix.mulVec,
    dotProduct, LinearMap.compLeft]
  rfl

private theorem idealFrame_ker (T : IdealPeriods M E η ρ) (y : Unit → E) :
    frameTorsionClass T.idealFrame y = 0 ↔ T.idele.inv * algebraMap E (𝔸f E) (y ()) ∈ Ô E := by
  rw [frameTorsionClass_apply, torsionClass_eq_zero]
  simp only [T.idealCoords]
  exact ⟨fun h ↦ h (), fun h ⟨⟩ ↦ h⟩

/-- Rational points of the Lie parameter space read in the conjugate CM type. -/
def periodVector (T : IdealPeriods M E η ρ) : (Unit → E) →+ (InfinitePlace E → ℂ) where
  toFun y i := ρ (Φ i (y ())) * T.vector i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_mul]

private theorem periodVector_injective (T : IdealPeriods M E η ρ) : Function.Injective T.periodVector := by
  intro x y h
  let i := Classical.arbitrary (InfinitePlace E)
  have r := mul_right_cancel₀ (T.vector_ne i) (congrFun h i)
  exact funext fun ⟨⟩ ↦ (Φ i).injective (ρ.injective r)

/-- Rational classes evaluated on the physical scheme. -/
private def rationalPoint (T : IdealPeriods M E η ρ) :
    (Unit → E) →ₗ[𝓞 E] (Over.mk (complexBase η) ⟶ M.group) := by
  let p := (markedExpMap (M := M) T.uniformisation).comp T.periodVector
  refine { __ := p, map_smul' := ?_ }
  intro a x
  change markedExpMap (M := M) T.uniformisation (T.periodVector (a • x)) =
    a • markedExpMap (M := M) T.uniformisation (T.periodVector x)
  refine Eq.trans (congrArg _ ?_) (T.cm a (T.periodVector x))
  funext i
  change ρ (Φ i ((a : E) * x ())) * _ = ρ (Φ i (a : E)) * (ρ (Φ i (x ())) * _)
  rw [map_mul,map_mul,mul_assoc]

private theorem rationalPoint_ker (T : IdealPeriods M E η ρ) (x : Unit → E) :
    T.rationalPoint x = 0 ↔ frameTorsionClass T.idealFrame x = 0 := by
  have ker := (marked_spec (M := M) T.uniformisation).1
  change markedExpMap (M := M) T.uniformisation (T.periodVector x) = 0 ↔ _
  rw [ker,T.periods,T.idealFrame_ker]
  constructor
  · rintro ⟨a,ha,h⟩
    have e := T.periodVector_injective (show T.periodVector x = T.periodVector (fun _ ↦ a) from h)
    simpa only [congrFun e ()] using ha
  · exact fun h ↦ ⟨_,h,rfl⟩

/-- The marked exponential on the full finite adelic torsion. -/
def idealTorsion (T : IdealPeriods M E η ρ) :
    AdelicTorsion E Unit →ₗ[𝓞 E] (Over.mk (complexBase η) ⟶ M.group) :=
  LinearMap.liftOfSurjective frameTorsionClass_surjective
    ⟨T.rationalPoint,fun x hx ↦ (T.rationalPoint_ker x).2 hx⟩

theorem idealTorsion_apply (T : IdealPeriods M E η ρ) (y : Unit → E) :
    T.idealTorsion (frameTorsionClass T.idealFrame y) =
      markedExpMap (M := M) T.uniformisation
        (fun i ↦ ρ (Φ i (y ())) * T.vector i) :=
  by
    exact (LinearMap.equivOfSurjective_apply (f := frameTorsionClass T.idealFrame) (g := T.rationalPoint)
    frameTorsionClass_surjective (fun x hx ↦ (T.rationalPoint_ker x).2 hx) (m := y))

theorem idealTorsion_injective (T : IdealPeriods M E η ρ) : Function.Injective T.idealTorsion := by
  apply (injective_iff_map_eq_zero _).2
  intro t ht
  obtain ⟨x,rfl⟩ := frameTorsionClass_surjective (g := T.idealFrame) t
  exact (T.rationalPoint_ker x).mp ((T.idealTorsion_apply x).symm.trans ht)

theorem mem_idealTorsion_range (T : IdealPeriods M E η ρ) (x : Over.mk (complexBase η) ⟶ M.group) :
    x ∈ T.idealTorsion.range ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨n,hn,h⟩ := exists_nsmul_adelicTorsion_eq_zero t
    exact ⟨n,hn,by rw [← map_nsmul,h,map_zero]⟩
  · rintro ⟨n,hn,h⟩
    obtain ⟨ker,onto⟩ := marked_spec (M := M) T.uniformisation
    obtain ⟨z,rfl⟩ := onto x
    have hz := (ker _).mp ((map_nsmul (markedExpMap (M := M) T.uniformisation) n z).trans h)
    obtain ⟨a,_,ha⟩ := (T.periods _).mp hz
    refine ⟨frameTorsionClass T.idealFrame (fun _ ↦ a / n),?_⟩
    rw [T.idealTorsion_apply]
    apply congrArg
    funext i
    have e : (n : ℂ) * z i = ρ (Φ i a) * T.vector i := by simpa using congrFun ha i
    rw [map_div₀,map_natCast,map_div₀,map_natCast,div_mul_eq_mul_div,div_eq_iff (Nat.cast_ne_zero.mpr hn)]
    exact e.symm.trans (mul_comm _ _)

end Colmez.Vacuum.IdealPeriods
