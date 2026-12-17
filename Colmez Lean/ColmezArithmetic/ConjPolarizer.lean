/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePolarizer.lean, lines 62–83 and 129–162,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjTrace
import ColmezArithmetic.ConjPositive
import ColmezArithmetic.SeparationVacuumTate

/-!
# The positive trace polarizer of the conjugate theta line
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Complex

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000

/-- A power of the line that embeds the initial fibre also embeds every conjugate. -/
theorem projective_power {K : Type} [Field K] {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {ι η : K →+* ℂ} {ρ : ℂ ≃+* ℂ} (hη : ρ.toRingHom.comp ι = η)
    {J : Type} {N : LineBundle ((Over.pullback (complexBase ι)).obj M.group).left J}
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase ι)).obj M.group).hom)
    {d : ℕ} (cls : N.picClass =
      d • (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left).picClass) :
    let Y := (Over.pullback (complexBase η)).obj M.group
    let L := M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
    ∃ D : LineBundle Y.left J, D.picClass = d • L.picClass ∧ D.IsProjEmbedding Y.hom := by
  subst η
  intro Y L
  obtain ⟨f,H,fac,_⟩ := exists_conjugateFibreProjection (M := M) (η := ι) ρ
  refine ⟨N.pull f.left,?_,emb.of_isPullback H.isPullback⟩
  change Pic.pull f.left N.picClass = d • L.picClass
  erw [cls,map_nsmul (Pic.pull f.left)]
  apply congrArg (d • ·)
  change ((M.line.pull _).pull f.left).picClass = (M.line.pull _).picClass
  erw [← LineBundle.pull_comp,fac]

variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}

theorem positive_trace (T : IdealPeriods M E η ρ) {j : E}
    {B : RealComplexForm (InfinitePlace E → ℂ)}
    (pos : IsPosRiemann B)
    (trace : ∀ a b : E, B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) =
        (Algebra.trace ℚ E (j * star b * a) : ℝ)) :
    ∀ i, 0 < ((@Φ (Fibre E ρ) _ _ i) j).im := by
  let p : (InfinitePlace (Fibre E ρ) → ℂ) →L[ℂ] (InfinitePlace E → ℂ) :=
    (LinearMap.pi (fun i : InfinitePlace E ↦ T.vector i • LinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace (Fibre E ρ) ↦ ℂ)
      ((places E ρ) i))).toContinuousLinearMap
  have eval (z : InfinitePlace (Fibre E ρ) → ℂ) (i : InfinitePlace E) : p z i = T.vector i * z ((places E ρ) i) := rfl
  have axis (a : E) : p (fun i ↦ @Φ (Fibre E ρ) _ _ i a) = T.periodVector (fun _ ↦ a) := by
    funext i
    rw [eval]
    change T.vector i * (@CMType.toPlaceEmbedding E _ (CMType.conjBy ρ)).Φ ((places E ρ) i) a = ρ (Φ i a) * T.vector i
    rw [CMType.conjBy_Phi]
    exact mul_comm _ _
  refine im_pos_of_positive_trace (E := Fibre E ρ) p ?_ pos j (fun a b ↦ ?_)
  · intro i h
    obtain ⟨v,rfl⟩ := ((places E ρ)).surjective i
    apply T.vector_ne v
    have h0 := congrFun h v
    change T.vector v * ((Pi.single ((places E ρ) v) 1 : InfinitePlace (Fibre E ρ) → ℂ) ((places E ρ) v)) = 0 at h0
    have one : (Pi.single ((places E ρ) v) 1 : InfinitePlace (Fibre E ρ) → ℂ) ((places E ρ) v) = 1 := Pi.single_eq_same ..
    rw [one,mul_one] at h0
    exact h0
  · erw [axis a,axis b]
    exact trace a b

variable [WeilData E] {ι : K →+* ℂ}

/-- Keep the actual frame and its form. Its rational trace and the signs of the
polarizer are both determined by the chosen integral polarization. -/
theorem exists_positive (T : IdealPeriods M E η ρ)
    (par : M.line.picClass.ParallelogramLaw) (hη : ρ.toRingHom.comp ι = η)
    {C : GeometricFibreChart ι M E} (cal : T.Calibrated C)
    {J : Type} [Finite J] {N : LineBundle ((Over.pullback (complexBase ι)).obj M.group).left J}
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase ι)).obj M.group).hom)
    {d : ℕ} (cls : N.picClass =
      d • (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left).picClass) :
    let L := M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
    let t := atGeneric (O := ℂ) T.uniformisation.expMap
    ∃ (j : E) (B : RealComplexForm (InfinitePlace E → ℂ)) (χ : (InfinitePlace E → ℂ) → ℂ)
      (F : AnalyticPowerFrame L t 1),
      algebraMap E (𝔸f E) j = T.finitePolarizer ∧ (∀ i, 0 < ((@Φ (Fibre E ρ) _ _ i) j).im) ∧
      IsAppellHumbert (L := T.uniformisation.lattice) B χ ∧
      (∀ l ∈ T.uniformisation.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      ∀ a b : E, B.riemannForm (T.periodVector (fun _ ↦ a)) (T.periodVector (fun _ ↦ b)) =
        (Algebra.trace ℚ E (j * star b * a) : ℝ) := by
  intro L t
  obtain ⟨j,B,χ,F,hj,data,shift,trace⟩ := T.exists_tracePolarizer par hη cal
  obtain ⟨D,hD,eD⟩ := projective_power (M := M) hη emb cls
  have pos := positive_of_projective_power T.uniformisation hD eD
    (parallelogram_fibre (M := M) η par) F data shift
  exact ⟨j,B,χ,F,hj,T.positive_trace pos trace,data,shift,trace⟩

end Colmez.Vacuum.IdealPeriods
