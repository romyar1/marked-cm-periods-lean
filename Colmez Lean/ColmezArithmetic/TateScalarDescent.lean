import ColmezArithmetic.SeparationTateRaw
import SharedLean.CM.ScalarDescent

/-!
# Descent of the finite Tate multiplier modulo principal ideles

A rational intertwiner for each automorphism of the stage over its
bottom field suffices. No reciprocity law over the reflex field is
required in this deduction. The inverse calculation adapts the fixed
idele argument of Axiom Math, revision c578e9b1, Apache 2.0,
`Lib/ClassField/Global/CMSplittingCharacters.lean`, lines 117–125.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez.Vacuum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def TateIntertwines (F : Type) [Field F] [NumberField F] [Algebra F E] (u : (𝔸f E)ˣ) : Prop :=
  ∀ g : E ≃ₐ[F] E, ∃ c : E, u.val = algebraMap E (𝔸f E) c * adeleMap (g : E →+* E) u.val

variable [IsGalois F E]

theorem bottom_idele_of_fixed (t : (𝔸f E)ˣ)
    (ht : ∀ g : E ≃ₐ[F] E, adeleMap (g : E →+* E) t.val = t.val) :
    ∃ b : (𝔸f F)ˣ, finAdeleIncl F E b.val = t.val := by
  have hi (g : E ≃ₐ[F] E) : adeleMap (g : E →+* E) t⁻¹.val = t⁻¹.val := by
    apply t.mul_right_inj.mp
    rw [t.mul_inv,← ht g,← map_mul,t.mul_inv,map_one]
  obtain ⟨b,hb⟩ := mem_range_finAdeleIncl_iff.mpr ht
  obtain ⟨c,hc⟩ := mem_range_finAdeleIncl_iff.mpr hi
  have he : b * c = 1 := adeleMap_injective (algebraMap F E)
    (by rw [map_mul,hb,hc,t.mul_inv,map_one])
  exact ⟨Units.mkOfMulEqOne b c he,hb⟩

theorem TateIntertwines.descend {u : (𝔸f E)ˣ} (h : TateIntertwines F u) :
    ∃ (r : Eˣ) (b : (𝔸f F)ˣ),
      finAdeleIncl F E b.val = algebraMap E (𝔸f E) r.val * u.val := by
  let s := fun g : E ≃ₐ[F] E => adeleMap (g : E →+* E)
  have hs (g k) : s (g * k) u.val = s g (s k u.val) :=
    (adeleMap_adeleMap (g : E →+* E) (k : E →+* E) _).symm
  obtain ⟨r,hr⟩ := fixed_rescaling s u hs (fun g x => adeleMap_algebraMap _ x) h
  exact ⟨r,bottom_idele_of_fixed (F := F) (principalIdele r * u) hr⟩

end Colmez.Vacuum
