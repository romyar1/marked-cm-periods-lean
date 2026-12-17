import ColmezArithmetic.StagePolarizedModel
import ColmezArithmetic.TateStageFamily
import ColmezArithmetic.TateSignedAxes
import ColmezArithmetic.TateSignedGraph
import ColmezArithmetic.SeparationWeilOpenMark

/-!
# The polarized stage from a signed line with conjugate charts

The atlas used at the integral zero section is allowed to change.
The chart for the Tate calculation still uses the original line.
-/
noncomputable section
open New New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)
    {J : Type} {N : LineBundle B.C.A.left J} {r : J → PointFn (Spec (of (𝓞 B.L)))}
    (hr : (N.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 B.L)))) ⟶ B.C.A).left).IsFrame r)
    (law : N.picClass.ParallelogramLaw)

set_option synthInstance.maxHeartbeats 340000 in
set_option maxHeartbeats 3000000 in
theorem polarized_of_signed
    (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 s.L) Q]
    (hQ : CMExponential.Projective Q)
    {p : (Over.map (New.Arakelov.complexBase σ₀)).obj Q ⟶ B.C.A}
    (hp : letI : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
          IsGroupBaseChange (R := 𝓞 s.L) _ p)
    {I : Type} {L : LineBundle Q.left I} {v : Uniformisation Q (TorusSpace s.L)}
    (signed : letI := s.weil.some.data
              SignedLine v L)
    (lat : letI := s.weil.some.data
           v.lattice = realLattice s.L Unit)
    (cls : (N.pull p.left).picClass = L.picClass)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p.left = (s.firstPoint M B g σ₀ h z).left)
    (others : ∀ σ : B.L →+* ℂ, σ ≠ σ₀ → ∃ ρ : ℂ ≃+* ℂ,
      ρ.toRingHom.comp σ₀ = σ ∧ s.ConjugateAt M B g σ₀ h hr law ρ) :
    letI := s.weil.some.data
    s.PolarizedAt M B := by
  let : WeilData s.L := s.weil.some.data
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  have hX : CMExponential.Projective (Refinement.fibre σ₀ B.C.A) :=
    projective_of_groupBaseChange hp hQ
  have horigin := @SignedLine.signed_axes s.L B.L s.fieldL s.typeL s.weil.some.data _ _
    _ B.C σ₀ B.isogeny.action _ _ Q _ _ p J N I L v (B.exponential h σ₀) _ (Equiv.refl _)
    (s.markedAxes M B) _ (s.direction_ne M B g σ₀) signed hp lat cls proj r hr law
  obtain ⟨g',he,hd⟩ := s.division_of_chart_family M B g σ₀ h hr law marked hX horigin others
  obtain ⟨D,_,q⟩ := @SignedLine.marking_of_rigid s.L B.L s.fieldL s.typeL s.weil.some.data _ _
    _ B.C σ₀ B.isogeny.action _ _ Q _ _ p J N I L v (B.exponential h σ₀) _ (Equiv.refl _)
    (s.markedAxes M B) _ (s.direction_ne M B g σ₀) signed (origin_axis marked) hp lat cls proj r hr hQ
  exact ⟨g',σ₀,h,Option J,D,none,marked,s.finite_congr M B g σ₀ h q he,hd,hX⟩

end Colmez.ChosenBottom.Stage
