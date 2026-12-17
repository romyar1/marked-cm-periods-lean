import ColmezArithmetic.SeparationVacuumMap

/-!
# Primitive Taylor identities determine the full transport

The input uses ordinary Weyl translates of the two normalized
sections. The conclusion keeps the Galois image of every nonintegral
semicharacter in the translate, as required for the Schur bound.
-/

noncomputable section
open New New.Space New.stdLattice NumberField Matrix Finset
open scoped Classical Matrix
namespace Colmez.Vacuum

variable {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) (V' : Space E' n ε)
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}

private theorem rescale {f : 𝒮 V} {g : 𝒮 V'} (h : IsJetConjugateToPi σ e s t f g)
    (a : ℂ) : IsJetConjugateToPi σ e s t (a • f) (σ a • g) := by
  unfold IsJetConjugateToPi at h ⊢
  rw [map_smul (V.jetSeriesPi s), map_smul (V'.jetSeriesPi t),
    MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul,
    map_mul, MvPowerSeries.map_C, h, map_mul, MvPowerSeries.rename_C]

theorem of_primitive_translates (H : Phases σ β n) {c₀ c : ℂ} (hc₀ : c₀ ≠ 0)
    (hj : ∀ x : n → 𝔸f E, IsJetConjugateToPi σ e s t
      (V.ϱ (finVec x) (c₀ • V.vacElem)) (V'.ϱ (finVec (β ∘ x)) (c • V'.vacElem))) :
    ∃ L : 𝒮 V →ₛₗ[σ] 𝒮 V', V.ScalesTranslationsTo V' σ β L ∧
      L (c₀ • V.vacElem) = c • V'.vacElem ∧
      ∀ x : n → 𝔸f E, IsJetConjugateToPi σ e s t
        (V.finHeisenbergOp x V.vacElem) (L (V.finHeisenbergOp x V.vacElem)) := by
  obtain ⟨L,hL,hv⟩ := operator V V' H (c / σ c₀)
  have hs : L (c₀ • V.vacElem) = c • V'.vacElem := by
    rw [map_smulₛₗ, hv, smul_smul, mul_div_cancel₀ _ ((map_ne_zero σ).mpr hc₀)]
  refine ⟨L,hL,hs,fun x => ?_⟩
  have ht : IsJetConjugateToPi σ e s t (V.ϱ (finVec x) (c₀ • V.vacElem))
      (L (V.ϱ (finVec x) (c₀ • V.vacElem))) := by
    rw [hL.map_rho (V.finitePart.smul_mem c₀ V.vacElem_mem_finitePart), hs]
    exact hj x
  have hu := rescale V V' ht (semichar x / c₀)
  rw [← map_smulₛₗ L, map_smul (V.ϱ (finVec x)), smul_smul, div_mul_cancel₀ _ hc₀] at hu
  exact hu

end Colmez.Vacuum
