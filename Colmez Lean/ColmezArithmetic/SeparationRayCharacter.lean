import ColmezArithmetic.SeparationRayArtin
import ColmezArithmetic.AbelianConductor
import ColmezArithmetic.RayAnalytic

/-!
# A primitive odd narrow ray character at the exact conductor

The global Artin character on the kernel field gives the finite
Euler coefficients and every real sign. The local ramification
calculation identifies precisely the finite conductor used here.
-/
noncomputable section
open NumberField TauCeti.ClassFieldTheory IntermediateField
open scoped Classical
namespace Colmez.Ray
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsAbelianGalois F K]

theorem exists_character (χ : (K ≃ₐ[F] K) →* ℂ) (hodd : TotallyOddLine χ) :
    ∃ ψ : DedekindZetaZeroFree.RayClassCharacter F
        (abelianConductor F (fixedField χ.ker)).finitePart,
      ψ.IsPrimitive ∧ ¬ ψ.IsPrincipal ∧ HasLocalValues χ ψ ∧ OddSigns ψ :=
  exists_character_of_conductor χ hodd (abelian_hasConductor χ)

variable (F K) in
theorem primitive_lines : PrimitiveLines F K := by
  intro χ hχ
  obtain ⟨ψ,hψ⟩ := exists_character χ hχ
  exact ⟨_,ψ,abelian_hasConductor χ,hψ⟩

end Colmez.Ray
