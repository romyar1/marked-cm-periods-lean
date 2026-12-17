/-
The density argument follows Axiom Math's
New/Derivatives/Vacuum/TraceOneThetaLine.lean, lines 513–527,
revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
Here the family is arbitrary and we compare scheme morphisms.
-/
import ColmezArithmetic.DiagonalPeriods
import Lib.General.Geometry.GeometricPoints

/-!
# Testing integral morphisms on a single complex fibre

The generic complex point is dense in the base. Smoothness lifts
density, and a surjective parameterization supplies all the points.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
namespace Colmez
variable {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {σ : L →+* ℂ}

theorem complex_base_dense (σ : L →+* ℂ) :
    IsDenseFamily (fun _ : Spec (of ℂ) => complexBase σ) := by
  have hinj := σ.injective.comp (IsFractionRing.injective (𝓞 L) L)
  have : IsDominant (complexBase σ) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (σ.comp (algebraMap (𝓞 L) L))).mpr ?_⟩
    exact (RingHom.injective_iff_ker_eq_bot _ |>.mp hinj).le.trans bot_le
  convert (complexBase σ).denseRange
  exact congrArg _ (by subsingleton)

theorem complex_hom_ext {Z : Type} {e : Z → (Over.mk (complexBase σ) ⟶ A)}
    (he : Function.Surjective e) {f g : A ⟶ B}
    (h : ∀ z, e z ≫ f = e z ≫ g) : f = g := by
  have hs : IsSeparatingFamily (fun z => (e z).left) := by
    refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom,
      (complex_base_dense σ).of_fibres A.hom ?_⟩
    intro _ p hp
    obtain ⟨z,hz⟩ := he (Over.homMk p hp)
    exact ⟨z,congrArg (fun x => x.left) hz⟩
  exact IsSeparatingFamily.hom_ext (η := fun _ => complexBase σ) (e := e) hs h

end Colmez
