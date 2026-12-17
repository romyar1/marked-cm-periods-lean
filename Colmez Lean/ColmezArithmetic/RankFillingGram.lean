import ColmezArithmetic.RankFillingTranslate
import ColmezArithmetic.RankGram

/-!
# The translated Gram estimate from the off-Bessel second moment

The scalar block computation adapts Axiom Math,
`New/Spanning/Unfolding/Moments.lean`, lines 404–427 and 446–454,
and the partition of the second moment adapts
`New/Spanning/Unfolding/MomentBounds.lean`, lines 56–71,
revision c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
The estimate itself is `New.Filling.secondMoment_compl_besselS_le`.
-/

noncomputable section
open New New.Filling Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical

namespace Colmez.RankFilling
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : S.ResidueGL → Module.End ℂ H} {P : Coordinates S →ₗ[ℂ] H}

private theorem secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (σ : S.ResidueGL) :
    secondMoment A {σ} = ∑ c : S.Classes, ∑ c' : S.Classes,
      ‖A c σ c'‖ ^ 2 / S.unipotentCovolume ^ 2 :=
  sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦
    sum_eq_single_of_mem σ (by simp) (by simp +contextual)

private theorem secondMoment_sum {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) [DecidablePred (· ∈ Ω)] :
    secondMoment A Ω = ∑ s : S.ResidueGL with s ∈ Ω, secondMoment A {s} := by
  simp only [secondMoment_singleton]
  rw [secondMoment, sum_comm_cycle]
  congr!

variable [LocallyUnramifiedCM E] [ok : S.IsAdmissible] (h : Blocks S R P)

include h in
set_option maxHeartbeats 1000000 in
theorem block_error (s : S.ResidueGL) :
    ∑ i : S.Classes × S.BesselCoord, ∑ j : S.Classes × S.BesselCoord,
      ‖⟪P (.single j 1), R s (P (.single i 1))⟫_ℂ -
        ⟪(.single j 1 : Coordinates S), translate S s (.single i 1)⟫_ℂ‖ ^ 2 =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) {s} := by
  have entry (x y : S.Classes × S.BesselCoord) :
      ‖⟪P (.single x 1), R s (P (.single y 1))⟫_ℂ -
        ⟪(.single x 1 : Coordinates S), translate S s (.single y 1)⟫_ℂ‖ =
      ‖S.amplitudeSum .full (S.ratMiddle E).besselSᶜ x.1 s y.1 (x.2,y.2) /
        S.unipotentCovolume‖ := by
    rw [← norm_star, star_sub, Complex.star_def, inner_conj_symm,
      inner_conj_symm, h s x y, amplitudeSum_eq_inter_compl_add_inter Set.univ (S.ratMiddle E).besselS]
    simp [translate, inner_single_right, add_div]
  rw [sum_comm]
  simp only [entry]
  simp [secondMoment, sum_filter, norm_sq_eq, sum_prod_type, sum_div, div_pow,
    sum_comm (α := S.Classes) (γ := S.BesselCoord)]

set_option maxHeartbeats 1000000 in
def gram (h : Blocks S R P) : RankBessel.MixedGram P S.b where
  I := S.Classes × S.BesselCoord
  basis := basisFun _ ℂ
  G := S.ResidueGL
  subgroup := univ.filter fun s ↦ s ∈ S.reducedImage besselS
  neighborhood := univ.filter fun s ↦ ∃ t ∈ S.reducedImage besselS, s 0 = t 0
  inhabited := ⟨1, mem_filter.mpr ⟨mem_univ _,one_mem _⟩⟩
  subset := fun s hs ↦ mem_filter.mpr ⟨mem_univ _,s,(mem_filter.mp hs).2,rfl⟩
  R := R
  r := translate S
  unitary _ hs := translate_unitary (mem_filter.mp hs).2
  estimate := by
    have hbound := secondMoment_compl_besselS_le (S := S) 0
    rw [secondMoment_sum] at hbound
    simp only [basisFun_apply, block_error h]
    refine hbound.trans_eq ?_
    rw [identitySecondMoment, ← Fintype.card_subtype, Fintype.card_eq_nat_card, inv_pow]
    simp only [Coordinates, finrank_euclideanSpace, Fintype.card_prod, sourceDim]
    ring

end Colmez.RankFilling
