import ColmezArithmetic.TerminalGlobalHalf

/-!
# A global clearing multiplier with unit adjoint

The multiplier is chosen for the reading and the CM type, before
choosing any displacement. Its norm is the square of N times an
integer prime to N.
-/
noncomputable section
open New NumberField Finset SharedLean.CM
open scoped Classical
namespace Colmez.Terminal
variable {E : Type} [Field E] [CMType E] {N : ℕ} [hp : Fact N.Prime]

theorem balanced_half (ι : ℂ ≃+* PadicAlgCl N) (hs : SplitsCompletely E N) :
    ∃ (δ : 𝓞 E) (m : ℕ), N.Coprime m ∧ δ * star δ = ((N * m : ℕ) : 𝓞 E) ^ 2 ∧
      ∀ i : InfinitePlace E, ‖ι (Φ i (star (δ : E)))‖ = 1 := by
  let := weight_split ι hs
  obtain ⟨u,t,hu,ht,hw⟩ := half_representative (weightPlaces E ι) N
  let τ := ι.toRingHom.comp (Φ (Classical.arbitrary (InfinitePlace E)))
  have hn : Ideal.span {(N : 𝓞 E)} ≠ ⊤ := by
    have h : Ideal.span {(N : 𝓞 E)} ≤ (placeOfEmb τ).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr (natCast_mem_placeOfEmb _)
    exact ne_top_of_le_ne_top (placeOfEmb τ).isPrime.ne_top h
  have hf (z : 𝓞 E) (hz : z ≠ 0) : Finite (𝓞 E ⧸ Ideal.span {z}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using hz)
  obtain ⟨δ,m,hm,hd,h⟩ := balanced_clearer hp.out hn hf hu ht
  refine ⟨δ,m,hm,hd,fun i => ?_⟩
  let σ := weightEmbedding ι.toRingHom i
  have hi : placeOfEmb σ ∈ weightPlaces E ι := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hz : δ ∉ (placeOfEmb σ).asIdeal := by
    rw [h _ (placeOfEmb σ).isMaximal (natCast_mem_placeOfEmb σ),
      hw _ (natCast_mem_placeOfEmb σ)]
    exact (weight_split ι hs).star_notMem _ hi
  exact le_antisymm (norm_ringOfIntegers_le σ δ)
    (le_of_not_gt (mt (mem_placeOfEmb σ δ).mpr hz))

end Colmez.Terminal
