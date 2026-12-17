import ColmezArithmetic.TatePeriodSymmetry
import New.Derivatives.Vacuum.MarkedFrameEndomorphisms

/-!
# The action of a cleared symmetry on all ideal coordinates

The density argument adapts Axiom Math c578e9b1, Apache 2.0,
`New/Derivatives/Vacuum/MarkedGeometricDescent.lean`, lines 20–49.
The multiplier in the target can be any nonzero field element.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety NumberField
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K E F : Type} [Field K] [Field E] [CMType E] [Field F]
    [Algebra F E] {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

section
variable [W : WeilData E] (C : GeometricFibreChart η M E)

theorem idealPoint_congr {x y : 𝔸f E} (h : W.α.inv * (x-y) ∈ Ô E) :
    C.idealPoint x = C.idealPoint y := by
  unfold GeometricFibreChart.idealPoint
  congr 2
  apply torsionClass_eq_iff.mpr
  intro i
  exact mul_sub W.α.inv x y ▸ h

theorem scaled_period (g : E ≃ₐ[F] E) (c : E)
    (φ : (Over.pullback (complexBase η)).obj M.group ⟶
      (Over.pullback (complexBase η)).obj M.group)
    (period : ∀ r : E, C.uniformization.expMap (realImage (fun _ : Unit => r)) ≫ φ =
      C.uniformization.expMap (realImage (fun _ : Unit => c * g r))) (x : 𝔸f E) :
    C.idealPoint x ≫ φ = C.idealPoint (algebraMap E (𝔸f E) c * adeleMap g.toRingHom x) := by
  let T := fun z => algebraMap E (𝔸f E) c * adeleMap g.toRingHom z
  let U : Set (𝔸f E) := {z | W.α.inv * (x-z) ∈ Ô E}
  let V : Set (𝔸f E) := {z | W.α.inv * (T x-T z) ∈ Ô E}
  have hu : IsOpen U := isOpen_Ô.preimage (by fun_prop)
  have hv : IsOpen V := isOpen_Ô.preimage (by dsimp [T]; fun_prop)
  obtain ⟨r,hr,hg⟩ := denseRange_algebraMap_finAdele.exists_mem_open (hu.inter hv)
    (show (U ∩ V).Nonempty from ⟨x,by simp [U,V]⟩)
  have h : C.idealPoint (T x) = C.idealPoint (T (algebraMap E (𝔸f E) r)) :=
    idealPoint_congr C hg
  change C.idealPoint x ≫ φ = C.idealPoint (T x)
  rw [idealPoint_congr C hr,h]
  unfold T
  rw [adeleMap_algebraMap,← map_mul,C.idealPoint_rat,C.idealPoint_rat,period]
  rfl

end

set_option maxHeartbeats 1200000 in
theorem scaled_automorphism {r : 𝓞 E} {n : ℕ} (W : MarkedWeil r n)
    (g : E ≃ₐ[F] E) (hj : g W.data.j = W.data.j)
    (hX : CMExponential.Projective ((Over.pullback (complexBase η)).obj M.group)) :
    letI := W.data
    ∀ C : GeometricFibreChart η M E, ∃ (c : E)
      (φ : (Over.pullback (complexBase η)).obj M.group ⟶
        (Over.pullback (complexBase η)).obj M.group),
      c ≠ 0 ∧ IsAdditive φ ∧ ∀ x : 𝔸f E, C.idealPoint x ≫ φ =
        C.idealPoint (algebraMap E (𝔸f E) c * adeleMap g.toRingHom x) := by
  let := W.data
  intro C
  obtain ⟨c,φ,hc,hφ,h⟩ := W.period_endomorphism g hj hX C.uniformization C.lattice_eq
  exact ⟨c,φ,hc,hφ,scaled_period C g c φ h⟩

end Colmez.Vacuum
