import ColmezArithmetic.SeparationRaySign
import ColmezArithmetic.SeparationRayOdd

/-!
# The character attached to a reciprocity map

Use the conductor of the kernel field at all finite places and impose
the full real part. Any smaller finite modulus with the same signs
would put its entire ray subgroup inside the kernel of reciprocity,
contradicting the conductor's defining property.
-/
noncomputable section
open NumberField TauCeti.GlobalNumberFields IntermediateField
open scoped Classical
namespace Colmez.Ray
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]

abbrev full (c : Modulus F) := narrow c.finitePart c.finitePart_ne_bot

theorem dvd_full (c : Modulus F) : c ∣ full c :=
  Modulus.dvd_iff.mpr ⟨dvd_rfl,Finset.subset_univ _⟩

variable [Algebra F K] [IsGalois F K] (χ : (K ≃ₐ[F] K) →* ℂ)
local notation "L" => (fixedField χ.ker)


theorem primitive_of_conductor (c : Modulus F) (rho : RayClassGroup (full c) →* (L ≃ₐ[F] L))
    (hmin : ∀ d : Modulus F, raySubgroup d ≤ (rho.comp (rayClassQuotient (full c))).ker → c ∣ d) :
    (character ((descended χ).comp rho)).IsPrimitive := by
  apply primitive
  intro d hd hd0 hdiv h
  have hc : c ∣ narrow d hd0 := by
    apply hmin
    intro x hx
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← descended_eq_one_iff χ]
    apply h
    rw [MonoidHom.mem_ker,classMap_rayClassQuotient,← MonoidHom.mem_ker,ker_rayClassQuotient]
    exact hx
  exact hd.not_ge (Ideal.dvd_iff_le.mp (Modulus.dvd_iff.mp hc).1)

set_option maxHeartbeats 1000000 in
theorem of_reciprocity (c : Modulus F) (rho : RayClassGroup (full c) →* (L ≃ₐ[F] L)) (hodd : TotallyOddLine χ) (hm : HasConductor χ c.finitePart)
    (hs : Function.Surjective rho)
    (hmin : ∀ d : Modulus F, raySubgroup d ≤ (rho.comp (rayClassQuotient (full c))).ker → c ∣ d)
    (hfin : ∀ (I : integralIdealsPrimeTo (full c)) (Q : Ideal (𝓞 L)) (_hQ : Q.IsPrime),
      Q.LiesOver (I : Ideal (𝓞 F)) →
        Algebra.IsUnramifiedAt (𝓞 F) Q ∧ IsArithFrobAt (𝓞 F) (rho (idealClass (full c) I)) Q)
    (hinf : ∀ (v : InfinitePlace F) (w : InfinitePlace L), w.LiesOver v → w.IsRamified F →
      ComplexEmbedding.IsConj w.embedding (rho (rayClassQuotient (full c)
        (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1))))) :
    ∃ ψ : DedekindZetaZeroFree.RayClassCharacter F c.finitePart,
      ψ.IsPrimitive ∧ ¬ ψ.IsPrincipal ∧ HasLocalValues χ ψ ∧ OddSigns ψ := by
  refine ⟨character (m := full c) ((descended χ).comp rho),primitive_of_conductor χ c rho hmin,
    nonprincipal χ rho hs hodd.nontrivial,local_values χ (m := full c) hm rho hfin,?_⟩
  apply oddSigns_of_local (f := c.finitePart) (hf := c.finitePart_ne_bot) ((descended χ).comp rho)
  intro v
  obtain ⟨w,hw⟩ := place_over (K := L) v.val
  obtain ⟨hr,hv⟩ := odd_ramified (odd_descended hodd) w
  exact hv _ (hinf _ w hw hr)

end Colmez.Ray
