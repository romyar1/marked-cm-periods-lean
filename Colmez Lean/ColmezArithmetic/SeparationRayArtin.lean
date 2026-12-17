import ColmezArithmetic.SeparationRayArch
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity

/-!
# The primitive odd ray character of a one-dimensional Artin character

Apply Tau Ceti's global reciprocity map to the abelian extension cut out
by the kernel, with conductor unchanged at all finite places.
-/
noncomputable section
open NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory IntermediateField
open scoped Classical
namespace Colmez.Ray
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsAbelianGalois F K]

theorem artin_sign {m : Modulus F} (hm : IsAdmissibleModulus F K m)
    (v : InfinitePlace F) (w : InfinitePlace K) [w.LiesOver v] (hw : w.IsRamified F) :
    ComplexEmbedding.IsConj w.embedding (rayClassArtinMap m hm
      (rayClassQuotient m (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1)))) := by
  rw [rayClassArtinMap_rayClassQuotient]
  exact idele_sign v w hw

set_option maxHeartbeats 1000000 in
theorem exists_character_of_conductor (χ : (K ≃ₐ[F] K) →* ℂ) (hodd : TotallyOddLine χ)
    (hm : HasConductor χ (abelianConductor F (fixedField χ.ker)).finitePart) :
    ∃ ψ : DedekindZetaZeroFree.RayClassCharacter F
        (abelianConductor F (fixedField χ.ker)).finitePart,
      ψ.IsPrimitive ∧ ¬ ψ.IsPrincipal ∧ HasLocalValues χ ψ ∧ OddSigns ψ := by
  let L := fixedField χ.ker
  let c := abelianConductor F L
  have hfull := (isAdmissibleModulus_abelianConductor F L).of_dvd (dvd_full c)
  refine of_reciprocity χ c (rayClassArtinMap _ hfull) hodd hm
    (rayClassArtinMap_surjective hfull) ?_ ?_ ?_
  · intro d hd
    rw [rayClassArtinMap_comp_rayClassQuotient,ker_ideleClassArtinMap] at hd
    exact (isAdmissibleModulus_iff_abelianConductor_dvd (K := F) (L := L) d).mp
      (isAdmissibleModulus_iff.mpr hd)
  · intro I Q hQ ho
    exact ⟨hfull.isUnramifiedAt_of_integralIdealsPrimeTo I Q,
      isArithFrobAt_rayClassArtinMap_idealClass hfull I Q⟩
  · intro v w ho hw
    exact artin_sign hfull v w hw

end Colmez.Ray
