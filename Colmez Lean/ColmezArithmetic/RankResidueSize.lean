import ColmezArithmetic.RankPairKernels

/-!
# The exact cardinality of the auxiliary residue ring

Conjugation interchanges the two principal ideals. Their quotient
rings therefore have the same cardinality, while their product has
the norm of the rational auxiliary integer.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Fintype
open scoped Classical
namespace Colmez.RankChain

theorem residue_size {E : Type} [Field E] [CMType E] (𝔪 : Modulus E)
    {b : 𝓞 E} (hb : 𝔪.ideal = Ideal.span {b}) {n : ℕ} (hn : b * star b = n) :
    card 𝔪.ResidueRing = n ^ card (InfinitePlace E) := by
  have hcard : card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
    simp [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have he : Ideal.absNorm (Ideal.span {b}) = Ideal.absNorm (Ideal.span {star b}) := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ (starRingAut : 𝓞 E ≃+* 𝓞 E) (by
      rw [Ideal.map_span, Set.image_singleton]; rfl)).toEquiv
  have hs : card 𝔪.ResidueRing ^ 2 = (n ^ card (InfinitePlace E)) ^ 2 := by
    rw [hcard,hb,sq]
    conv_lhs => rhs; rw [he]
    rw [← map_mul, Ideal.span_singleton_mul_span_singleton, hn, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace, ← pow_mul, mul_comm]
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hs

theorem card_general_linear {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Fintype R] :
    card (GL ι R) ≤ card R ^ (card ι ^ 2) := by
  refine (card_le_of_injective (fun g : GL ι R ↦ g.val) (fun _ _ he ↦ Units.ext he)).trans_eq ?_
  rw [card_congr Matrix.of.symm,card_fun,card_fun, ← pow_mul, sq]

end Colmez.RankChain
namespace Colmez.ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

theorem residue_card : card (s.characters hx l hc).𝔪.ResidueRing = (l.p₀ * l.p₁) ^ s.f :=
  residue_size _ (s.characters hx l hc).ideal (s.branch hx l hc).aux_norm

end Colmez.ChosenBottom.Stage
