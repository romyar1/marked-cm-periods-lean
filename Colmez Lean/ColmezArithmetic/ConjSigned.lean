/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugateSignedLine.lean, lines 36–47 and 86–107,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjGraph
import ColmezArithmetic.TateCharts

/-!
# The signed chart on an exponential with prescribed characteristic
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Complex New.ThetaTori Colmez.Vacuum.Refinement
open scoped MonoidalCategory
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000

/-- Equivariance on the integral projection gives equivariance of the
exponential in the actual geometric fibre. -/
theorem cm_on_fibre {K R V : Type} [Field K] [Ring R] [FinComplexSpace V] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj R M.group]
    (u : Uniformisation ((Over.pullback (complexBase ι)).obj M.group) V) (a : R) (A : V → V)
    (cm : ∀ z, markedExpMap (M := M) u (A z) = a • markedExpMap u z) (z : V) :
    u.expMap (A z) = a • u.expMap z := by
  let H := isGroupBaseChange_counit (A := M.group) (O := R) (complexBase ι)
  apply H.pointEquiv.injective
  apply (cancel_epi (complexBaseIso ι).hom).mp
  rw [map_smul,ModuleObj.comp_smul]
  exact cm z

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group] {η : K →+* ℂ}
local notation "Z" => InfinitePlace E × Unit → ℂ
local notation "H₀" => fockForm (InfinitePlace E × Unit)

/-- An integral graph of a trace-one scalar congruent to the characteristic
modulo two determines the sign on the specified analytic exponential. -/
theorem signed_axes (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) Z)
    (lat : u.lattice = realLattice E Unit)
    (a : 𝓞 E) (ha : star a = 1 - a)
    (hcgr : (2 : 𝓞 E) ∣ traceOneStarInt E - (1-a))
    (graph : (ratio M.line a).picClass = 0)
    (cm : ∀ z, markedExpMap (M := M) u (cmActionFock E Unit a z) = a • markedExpMap u z)
    {χ : Z → ℂ} (F : AnalyticPowerFrame
      (M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) 1)
    (data : IsAppellHumbert (L := realLattice E Unit) H₀ χ)
    (shift : ∀ l ∈ realLattice E Unit, ∀ z i,
      LandsIn (atGeneric (O := ℂ) u.expMap z)
        ((M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).opens i) →
      F.value (z+l) i = χ l * exp (H₀ l z + H₀ l l / 2) * F.value z i) :
    SignedAxes M η E (markedExpMap (M := M) u) := by
  let A := (Over.pullback (complexBase η)).obj M.group
  let B := cmActionFock E Unit a
  let H := H₀
  let t := atGeneric (O := ℂ) u.expMap
  let L : LineBundle A.left M.chart :=
    M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
  let b := (a • 𝟙 A).left
  let c := (𝟙 A + a • 𝟙 A).left
  have target := cm_on_fibre (M := M) u a B cm
  have hb (z) : t (B z) = t z ≫ b := by
    change (u.expMap (B z)).left = (u.expMap z).left ≫ (a • 𝟙 A).left
    rw [target,← Over.comp_left,ModuleObj.comp_smul,Category.comp_id]
  have hc (z) : t (z+B z) = t z ≫ c := by
    change (u.expMap (z+B z)).left = (u.expMap z).left ≫ (𝟙 A + a • 𝟙 A).left
    rw [map_add,target,← Over.comp_left,comp_add,ModuleObj.comp_smul,Category.comp_id]
  have pic := fibre_graph (M := M) graph η
  have herm := isHermitianAction_realLattice E Unit
  have adj (x y) : H (B x) y + H x (B y) = H x y := by
    have h := herm.adjoint (show 𝓞 E from a) x y
    have starA : star a = 1 - a := ha
    rw [starA, map_sub, map_one] at h
    change H (B x) y = H x (y - B y) at h
    rw [h,map_sub]; abel
  obtain ⟨D, signed⟩ := exists_traceOne_graph_frame (L := L) (M := L) (t := t) H data B
    (herm.map_mem a) adj b c hb hc pic u.holomorphicAt (lat ▸ u.atGeneric_add_of_mem) F (by
      intro l hl
      refine ⟨χ l * exp (H l l / 2), mul_ne_zero (data.ne_zero hl) (exp_ne_zero _), fun z i hi ↦ ?_⟩
      rw [shift l hl z i hi, exp_add]; ring)
  obtain ⟨C,he,_⟩ := exists_signedCharts_of_frame M u lat D (by
    intro γ hγ z i hi
    have hl := mem_realLattice.mpr ⟨γ,hγ,rfl⟩
    have congr := canonicalMultiplier_congr (E := E) hcgr hl
    have eqn := signed (realImage γ) hl z i hi
    dsimp only [B] at eqn
    rw [← congr,canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit)] at eqn
    exact eqn)
  exact ⟨⟨u,lat,C,he⟩,rfl⟩

end Colmez.Vacuum.IdealPeriods
