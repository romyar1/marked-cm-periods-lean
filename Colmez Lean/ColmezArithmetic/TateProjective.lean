import ColmezArithmetic.TateFamily
import ColmezArithmetic.TateIntertwiner

/-!
# Normalization from a projective signed chart

The integral period ideal may change under a relative automorphism.
Clearing its denominators gives an algebraic endomorphism. On the
conjugate fibre this endomorphism detects the rational coboundary.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K E F L : Type} [Field K] [NumberField K] [Field E] [CMType E]
    [Field F] [CMType F] [Algebra F E] [IsGalois F E] [Field L] [CMType L]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 E) M.group]
    {f : TorusSpace E →+ (Over.mk (complexBase η) ⟶ M.group)}
    {f' : ∀ ρ : ℂ ≃+* ℂ, TorusSpace (Fibre E ρ) →+
      (Over.mk (complexBase (ρ.toRingHom.comp η)) ⟶ M.group)}

set_option maxHeartbeats 2400000 in
theorem projective_normalization {r : 𝓞 E} {n : ℕ} (U : MarkedWeil r n)
    (d : BottomData L F) (hu : UnitCertificate E)
    (fix : ∀ g : Gal(E/F), g U.data.j = U.data.j)
    (law : M.line.picClass.ParallelogramLaw)
    (hX : CMExponential.Projective ((Over.pullback (complexBase η)).obj M.group))
    (act : ∀ (b : 𝓞 E) z, f (diagonal b z) = b • f z)
    (action : ∀ (ρ : ℂ ≃+* ℂ) (b : 𝓞 (Fibre E ρ)) z,
      f' ρ (diagonal b z) = (show 𝓞 E from b) • f' ρ z)
    (origin : letI := U.data
              SignedAxes M η E f)
    (j' : (K →+* ℂ) → E) (hj : j' η = U.data.j)
    (charts : ∀ ρ : ℂ ≃+* ℂ, ∃ V : WeilData (Fibre E ρ),
      (show E from V.j) = j' (ρ.toRingHom.comp η) ∧
      letI := V
      SignedAxes M (ρ.toRingHom.comp η) (Fibre E ρ) (f' ρ)) :
    letI := U.data
    NormalizedFamily F M η f f' hu := by
  let := U.data
  obtain ⟨C,hC,hf⟩ := origin.marked act
  refine normalize_family hu law C hC hf j' hj charts action ?_
  intro ρ V D hD
  let R := signedTate ρ C D hC hD law
  have hi : TateIntertwines F R.u :=
    conjugate_intertwines ρ C D hC hD (fun g => scaled_automorphism U g (fix g) hX C)
  exact R.chart_scale d hi

end Colmez.Vacuum
