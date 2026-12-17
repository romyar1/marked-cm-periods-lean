import ColmezArithmetic.SeparationTateNormalize
import ColmezArithmetic.SeparationTateFractional
import ColmezArithmetic.SeparationTateDescent

/-!
# Reduction from one bottom Tate idele to a normalized generator

Conjugation, integrality and the congruence modulo four descend from
the stage. No separate choice of an ideal factorization is needed.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.Tate
variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    [W : WeilData E] {σ : ℂ ≃+* ℂ} (T : Tate E σ)

theorem congruence_descends {t : F} (ht : algebraMap F E t = T.t) :
    ∃ d : 𝓞 F, t - 1 = 4 * (d : F) := by
  let f := IsScalarTower.toAlgHom ℤ F E
  have h : f ((t - 1) / 4) = (T.d : E) := by
    change algebraMap F E ((t - 1) / 4) = _
    rw [map_div₀,map_sub,map_one,map_ofNat,ht,T.congruent]
    exact mul_div_cancel_left₀ _ (by norm_num)
  have hd : IsIntegral ℤ ((t - 1) / 4) := by
    apply (isIntegral_algHom_iff f f.injective).mp
    rw [h]
    exact T.d.property
  refine ⟨⟨_,hd⟩,?_⟩
  change t - 1 = 4 * ((t - 1) / 4)
  ring

variable [IsGalois F E]

theorem bottom_of_idele {u : (𝔸f F)ˣ} (hu : finAdeleIncl F E u.val = T.u.val)
    : ∃ x : BottomFactor F, T.t = algebraMap F E x.t := by
  obtain ⟨t,ht,he⟩ := T.norm_descends hu
  obtain ⟨d,hd⟩ := T.congruence_descends ht
  let a : 𝓞 F := 1 + 4 * d
  have ha : (a : F) = t := by
    change algebraMap (𝓞 F) F (1 + 4 * d) = _
    rw [map_add,map_one,map_mul,map_ofNat]
    change 1 + 4 * (d : F) = t
    linear_combination -hd
  have hat : algebraMap F E a = T.t := by rw [ha,ht]
  have hn : a ≠ 0 := fun h => T.ne (by rw [← hat,h]; exact map_zero _)
  have hr : star a = a := by
    apply RingOfIntegers.ext
    apply (algebraMap F E).injective
    change algebraMap F E (star (a : F)) = _
    rw [map_star_CM,hat,T.real]
  obtain ⟨b,hb⟩ := BottomFactor.polarized_of_idelic (ε := cyclotomic F σ) hn hr (by rw [ha]; exact he)
  exact ⟨⟨b,a,hn,hr,⟨d,by dsimp [a]; ring⟩,hb⟩,hat.symm⟩

theorem minimal_of_idele {u : (𝔸f F)ˣ} (hu : finAdeleIncl F E u.val = T.u.val)
    :
    ∃ (S : Tate E σ) (y : BottomFactor F), T.Rescaled F S ∧ y.Minimal ∧
      S.t = algebraMap F E y.t := by
  obtain ⟨_,ht⟩ := T.bottom_of_idele hu
  exact T.exists_minimal ht

end Colmez.Vacuum.Tate
