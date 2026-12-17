/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedSignedCommutator.lean, lines 62–84,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjPositive
import ColmezArithmetic.TateCharts
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-!
# The measured polarization of a signed chart
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Complex New.ThetaTori

set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1700000

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} {η : K →+* ℂ}
    {J : Type} {N : LineBundle ((Over.pullback (complexBase η)).obj M.group).left J}
    {d : ℕ}

local notation "Z" => InfinitePlace E × Unit → ℂ
local notation "H₀" => fockForm (InfinitePlace E × Unit)

/-- The section coordinates of a power have their expected type in the marked chart. -/
theorem chart_system (C : GeometricFibreChart η M E) (gen : N.IsLinearSystem)
    (cls : N.picClass =
      d • (M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass) :
    ∃ θ, Nonempty (HasThetaCoords C.uniformization.lattice
      (atGeneric (O := ℂ) C.uniformization.expMap) N (d • H₀)
      (canonicalMultiplier H₀ (cmActionFock E Unit (traceOneStarInt E)) ^ d) θ) := by
  let u := C.uniformization
  let π := ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
  let t := atGeneric (O := ℂ) u.expMap
  have point (z) : t z ≫ π = (C.chart.expMap z).left := by
    rw [C.exp_eq]
    exact (complexPointEquiv_left (M := M) (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase η)) _).symm
  have lands {z i} (hi : LandsIn (t z) ((M.line.pull π).opens i)) :
      LandsIn (C.chart.expMap z).left (M.line.opens i) := point z ▸ landsIn_preimage.mp hi
  let F : AnalyticPowerFrame (M.line.pull π) t 1 :=
    { value := C.chart.basis
      unit := fun _ _ hi ↦ C.chart.nonzero _ _ (lands hi)
      analytic := fun _ _ hi ↦ C.chart.analytic _ _ (lands hi)
      changeChart := fun z i j hi hj ↦ by
        simpa only [pow_one, LineBundle.pull_transition,PointFn.pull,point] using
          C.chart.transition z i j (lands hi) (lands hj) }
  have data := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  rw [← C.lattice_eq] at data
  exact exists_thetaCoords_power F u.holomorphicAt gen u.atGeneric_add_of_mem data (by
    intro l hl z i hi
    rw [C.lattice_eq] at hl
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hl
    simpa only [F,canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit), ahMultiplier] using
      C.chart.automorphy γ hγ z i (lands hi)) cls

/-- Compare the Riemann form of any analytic frame of a generated power
with the Fock form along the specified axes. -/
theorem comparison {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) V)
    (p : Z ≃L[ℂ] V)
    (axes : SignedAxes M η E (markedExpMap (M := M) (u.ofLinearEquiv p)))
    (gen : N.IsLinearSystem)
    (cls : N.picClass =
      d • (M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass)
    {B : RealComplexForm V} {χ : V → ℂ}
    (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    (data : IsAppellHumbert (L := u.lattice) B χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i,
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (x y : Z) : B.riemannForm (p x) (p y) = d • (fockForm (InfinitePlace E × Unit)).riemannForm x y := by
  obtain ⟨C,hC⟩ := axes
  obtain ⟨θ,⟨H⟩⟩ := chart_system C gen cls
  have eq (z : Z) : C.uniformization.expMap z = u.expMap (p z) := by
    apply (complexPointEquiv (M := M)
      (isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η))).injective
    exact DFunLike.congr_fun hC z
  have hp (l) (hl : l ∈ C.uniformization.lattice) : p l ∈ u.lattice := by
    rwa [u.eq_zero_iff,← eq,← C.uniformization.eq_zero_iff]
  let G : AnalyticPowerFrame N (fun z => atGeneric (O := ℂ) u.expMap (p z)) 1 :=
    ⟨fun z i => F.value (p z) i,fun z i => F.unit (p z) i,
      fun z i hi => (F.analytic (p z) i hi).comp (p.toContinuousLinearMap.analyticAt _),
      fun z i j => F.changeChart (p z) i j⟩
  let B' := B.pullForm p.toContinuousLinearMap
  have ah : IsAppellHumbert (L := C.uniformization.lattice) B' (fun z => χ (p z)) := by
    refine ⟨fun _ _ => data.re_symm _ _,fun l hl => data.norm_eq_one _ (hp _ hl),?_⟩
    intro l hl m hm
    rw [map_add]
    exact data.semicharacter _ (hp _ hl) _ (hp _ hm)
  have he : (fun z => atGeneric (O := ℂ) u.expMap (p z)) =
      atGeneric (O := ℂ) C.uniformization.expMap := funext fun z => congrArg Over.Hom.left (eq z).symm
  obtain ⟨φ,⟨H'⟩⟩ := G.exists_thetaCoords (he.symm ▸ C.uniformization.holomorphicAt) gen
    (fun l hl z => by rw [map_add,u.atGeneric_add_of_mem _ (hp _ hl)]) ah (by
      intro l hl z i _
      change F.value (p (z+l)) i = _
      rw [map_add]
      exact shift _ (hp _ hl) _ _)
  rw [he] at H'
  have forms := (H'.riemannForm_eq_of_isFrame H (LineBundle.IsIsomorphic.refl N).choose_spec
    C.uniformization.holomorphicAt C.uniformization.atGeneric_add_of_mem).1
  change RealComplexForm.riemannForm B' x y = _
  rw [forms,map_nsmul]
  rfl

end Colmez.Vacuum.IdealPeriods
