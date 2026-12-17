/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePeriodPairing.lean, lines 24–140,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjCalibration
import New.Derivatives.Vacuum.MarkedSignedFibrePairing

/-!
# The conjugate polarization on rational divisions
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open New.stdLattice Complex
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

theorem parallelogram_fibre {K : Type} [Field K] {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    (η : K →+* ℂ) (par : M.line.picClass.ParallelogramLaw) :
    Pic.ParallelogramLaw (A := (Over.pullback (complexBase η)).obj M.group)
      (M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass :=
  parallelogramLaw_baseChange (isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)) par

variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}

/-- Finite coordinates of a rational period in the calibrated ideal. -/
def numerator (T : IdealPeriods M E η ρ) (a : E)
    (ha : T.idele.inv * algebraMap E (𝔸f E) a ∈ Ô E) : Ô E := ⟨_,ha⟩

private theorem divisionLabel (T : IdealPeriods M E η ρ) (a : E)
    (ha : T.idele.inv * algebraMap E (𝔸f E) a ∈ Ô E) (n : ℕ) (hn : n ≠ 0) :
    frameTorsionClass T.idealFrame (fun _ ↦ a / n) =
      torsionClass (fun _ : Unit ↦ (isUnit_natCast_finAdele hn).unit.inv * (T.numerator a ha).val) := by
  rw [frameTorsionClass_apply]
  apply congrArg
  funext i
  change frameCoords T.idealFrame (fun _ ↦ a / n) i = _
  rw [T.idealCoords]
  let b := (isUnit_natCast_finAdele (E := E) hn).unit
  change T.idele.inv * algebraMap E (𝔸f E) (a / n) = b.inv * (T.idele.inv * _)
  have mulN : b.val * algebraMap E (𝔸f E) (a / n) = algebraMap E (𝔸f E) a := by
    change (n : 𝔸f E) * _ = _
    rw [← map_natCast (algebraMap E (𝔸f E)), ← map_mul]
    congr 1
    field_simp
  rw [← mulN, mul_left_comm b.inv]
  exact congrArg (T.idele.inv * ·) (b.inv_mul_cancel_left _).symm

variable [WeilData E] {ι : K →+* ℂ}

/-- Read both divisions of a physical period with the same native torsion label. -/
private theorem nativeDivision (T : IdealPeriods M E η ρ)
    {C : GeometricFibreChart ι M E} (cal : T.Calibrated C)
    (a : E) (ha : T.idele.inv * algebraMap E (𝔸f E) a ∈ Ô E) (n : ℕ) (hn : n ≠ 0) :
    let b := (isUnit_natCast_finAdele (E := E) hn).unit
    ∃ γ : Unit → E, torsionClass (finiteImage γ) =
        torsionClass (fun _ : Unit ↦ b.inv * (T.numerator a ha).val) ∧
      (n : E) • γ ∈ idealLattice E Unit ∧
      specMap ρ.toRingHom ≫ (markedExpMap (M := M) C.uniformization (realImage γ)).left =
        (markedExpMap (M := M) T.uniformisation
          (T.periodVector (fun _ ↦ a / n))).left := by
  intro b
  let x : Unit → 𝔸f E := fun _ ↦ b.inv * (T.numerator a ha).val
  obtain ⟨γ,hγ⟩ := exists_markedLabel (E := E) (torsionClass x)
  refine ⟨γ,hγ,?_,?_⟩
  · apply (ERH.CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff n γ).1
    rw [hγ,← map_nsmul,torsionClass_eq_zero]
    intro i
    change n • (b.inv * (T.numerator a ha).val) ∈ Ô E
    rw [nsmul_eq_mul,show (n : 𝔸f E) = b.val from rfl, ← mul_assoc, b.val_inv, one_mul]
    exact ha
  · have src := markedTorsionPoint_apply (M := M)
        (E := E) C.uniformization C.lattice_eq γ
    have dst := T.idealTorsion_apply (fun _ ↦ a / n)
    rw [hγ] at src
    rw [T.divisionLabel a ha n hn] at dst
    exact (congrArg (fun p ↦ specMap ρ.toRingHom ≫ Over.Hom.left p) src.symm).trans
      ((cal x).trans (congrArg Over.Hom.left dst))

/-- The algebraic commutator of the actual conjugate line on all divisions of
a pair of rational periods. Its scalar is computed solely on the native fibre. -/
theorem divisionCommutator (T : IdealPeriods M E η ρ)
    (par : M.line.picClass.ParallelogramLaw) (hη : ρ.toRingHom.comp ι = η)
    {C : GeometricFibreChart ι M E} (cal : T.Calibrated C)
    (n : ℕ) (hn : n ≠ 0) (a b : E)
    (ha : T.idele.inv * algebraMap E (𝔸f E) a ∈ Ô E)
    (hb : T.idele.inv * algebraMap E (𝔸f E) b ∈ Ô E) :
    HasFibreCommutator ((M.line.pull
      ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).pow n)
      (T.uniformisation.expMap (T.periodVector (fun _ ↦ a / n)))
      (T.uniformisation.expMap (T.periodVector (fun _ ↦ b / n)))
      (ρ (markedDivisionPair E n hn (T.numerator b hb) (T.numerator a ha))) := by
  subst η
  obtain ⟨γ,hγ,hp,hx⟩ := T.nativeDivision cal a ha n hn
  obtain ⟨δ,hδ,hq,hy⟩ := T.nativeDivision cal b hb n hn
  have comm := conjugateFibreCommutator_of_division ρ C par γ δ hx hy hp hq
  rwa [ratPhase_eq_markedDivisionPair hn (T.numerator b hb) (T.numerator a ha) δ γ hδ hγ] at comm

omit [WeilData E] in
/-- The same period vector on a rational fractional multiple. -/
theorem periodVector_divNat (T : IdealPeriods M E η ρ) (a : E) (n : ℕ) :
    T.periodVector (fun _ ↦ a / n) = (n : ℝ)⁻¹ • T.periodVector (fun _ ↦ a) := by
  funext i

  change ρ ((Φ i) (a / n)) * T.vector i = (n : ℝ)⁻¹ • (ρ ((Φ i) a) * T.vector i)
  simp only [map_div₀, map_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [div_eq_mul_inv]
  ring

/-- The Riemann form of the actual theta line is computed modulo each positive
integer from the same generator of its conjugate period ideal. -/
theorem exists_polarization (T : IdealPeriods M E η ρ)
    (par : M.line.picClass.ParallelogramLaw) (hη : ρ.toRingHom.comp ι = η)
    {C : GeometricFibreChart ι M E} (cal : T.Calibrated C) :
    let L := M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
    let t := atGeneric (O := ℂ) T.uniformisation.expMap
    ∃ (B : RealComplexForm (InfinitePlace E → ℂ)) (χ : (InfinitePlace E → ℂ) → ℂ) (F : AnalyticPowerFrame L t 1),
      IsAppellHumbert (L := T.uniformisation.lattice) B χ ∧
      (∀ l ∈ T.uniformisation.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      ∀ (n : ℕ) (hn : n ≠ 0) (a b : E) (ha : T.idele.inv * algebraMap E _ a ∈ Ô E)
        (hb : T.idele.inv * algebraMap E _ b ∈ Ô E),
        (Real.fourierChar (B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) / n) : ℂ) =
          ρ (markedDivisionPair E n hn (T.numerator b hb) (T.numerator a ha)) := by
  intro L t
  have parF : Pic.ParallelogramLaw (A := (Over.pullback (complexBase η)).obj M.group) L.picClass :=
    parallelogram_fibre (M := M) η par
  obtain ⟨B,χ,F,data,shift⟩ := exists_frame_of_parallelogram T.uniformisation L parF
  refine ⟨B,χ,F,data,shift,?_⟩
  intro n hn a b ha hb
  have comm := T.divisionCommutator par hη cal n hn a b ha hb
  have phase := power_riemannPhase_of_fibreCommutator T.uniformisation F data (fun l hl z i _ ↦ shift l hl z i) n comm
  rw [RealComplexForm.riemannPhase, T.periodVector_divNat, T.periodVector_divNat] at phase
  have rescale (x y : InfinitePlace E → ℂ) :
      (n • B).riemannForm ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) = B.riemannForm x y / n := by
    simp [LinearMap.smul_apply, nsmul_eq_mul, field, Nat.cast_ne_zero.mpr hn]
  rw [rescale] at phase
  exact phase.symm

end Colmez.Vacuum.IdealPeriods
