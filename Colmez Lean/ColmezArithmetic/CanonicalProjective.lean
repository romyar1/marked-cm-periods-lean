import ColmezArithmetic.CanonicalCoverage
import ColmezArithmetic.CanonicalGeometric
import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices
import Lib.Shimura.WeakNeron.TorsionPolarization.SymmetricSection

/-!
# Projectivity and the intrinsic geometric height

A symmetric line with an affine nonvanishing locus exists on any
abelian scheme over a field. Over an algebraically closed field the
theorem of the cube gives the parallelogram law. The opposite-translate
construction then supplies a projective embedding with the same law.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open New.WeakNeron.TorsionPolarization
open scoped Classical
namespace Colmez

/-- A projective system with the parallelogram law exists over every
algebraically closed field, including in positive characteristic. -/
theorem exists_projective_system {k : Type} [Field k] [IsAlgClosed k]
    (B : Over (Spec (of k))) [IsAbelianScheme B] :
    ∃ (J : Type) (_ : Finite J) (N : LineBundle B.left J),
      N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw := by
  let : B.left.Over (Spec (of k)) := ⟨B.hom⟩
  obtain ⟨L,s,U,hL,ha,hn,hs,_⟩ := exists_symmetric_affine_section B
  have cube := field_cube_of_constantProjectiveSectionMatrix constantProjectiveSectionMatrix k
  exact Projectivity.powers_embed L s U (cube.parallelogramLaw hL) hs ha hn

theorem projective_over_algClosed {k : Type} [Field k] [IsAlgClosed k]
    (B : Over (Spec (of k))) [IsAbelianScheme B] : HasProjEmbedding B.hom := by
  obtain ⟨J,hJ,N,hn,_⟩ := exists_projective_system B
  exact ⟨hn⟩

theorem CMExponential.projective_complex (B : Over (Spec (of ℂ))) [IsAbelianScheme B] :
    CMExponential.Projective B := exists_projective_system B

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {Φ : EmbeddingType E} {h : ℝ}

theorem GeometricHeight.analytic (hg : GeometricHeight Φ h) : AnalyticHeight Φ h := by
  obtain ⟨L,hL,hN,σ,n,e,A,hA,act,hi,hr,sm,hu,hh⟩ := hg
  exact ⟨L,hL,hN,σ,n,e,A,hA,act,hi,hr,sm,hu,CMExponential.projective_complex _,hh⟩

theorem geometricHeight_iff_analytic (Φ : EmbeddingType E) (h : ℝ) :
    GeometricHeight Φ h ↔ AnalyticHeight Φ h :=
  ⟨GeometricHeight.analytic,AnalyticHeight.geometric⟩

theorem geometricHeight_iff_canonical (Φ : EmbeddingType E) (h : ℝ) :
    GeometricHeight Φ h ↔ SchemeHeight (galoisClosureC E).val Φ h :=
  (geometricHeight_iff_analytic Φ h).trans (analyticHeight_iff_canonical Φ h)

theorem geometricHeight_iff_schemeHeight [IsGalois ℚ K] (ρ : E →ₐ[ℚ] K)
    (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (h : ℝ) :
    GeometricHeight Φ h ↔ SchemeHeight ι Φ h :=
  (geometricHeight_iff_analytic Φ h).trans (analyticHeight_iff_schemeHeight ρ ι Φ h)

end Colmez
