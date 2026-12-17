import ColmezArithmetic.RankFillingFrame
import ColmezArithmetic.RankFillingIdeal
import New.Spanning.Unfolding.Climbing

/-!
# The source level as a preimage in a filling

At an integral point the auxiliary congruence is equivalent to
trivial reduction at each chosen place. The extra row congruence is
exactly the condition for its image to stabilize the filling lattice.
-/

noncomputable section
open New New.Space NumberField
open scoped Classical

namespace Colmez.RankFilling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {𝔪 : Modulus E} {u : 𝓞 E} (h : IdealMatch S 𝔪) (hm : 𝔪.ideal = Ideal.span {u})

include h hm

theorem aux_iff (k : stdLevel E 𝔰.κ) :
    k.val ∈ principalLevel 𝔰.κ u ↔
      ∀ i : Fin 2, ∀ w : S.chosenPlaces i, stdLevel.reduceAt w.val k = 1 := by
  rw [𝔪.mem_principalLevel_iff hm k, ← (restrictGL_bijective (ι := 𝔰.κ) h).1.eq_iff,
    restrictGL_reduction, map_one]
  constructor
  · exact fun hk i w ↦ congrFun hk ⟨i,w⟩
  · exact fun hk ↦ funext fun p ↦ hk p.1 p.2

theorem reduction_iff {k : Gf E 𝔰.κ} (hk : S.inclHFin k ∈ S.latticeStabilizer) :
    S.reduction ⟨S.inclHFin k, hk⟩ = 1 ↔ k ∈ principalLevel 𝔰.κ u := by
  rw [aux_iff S h hm ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp hk).1⟩]
  exact ⟨fun he i w ↦ (S.reduction_inclHFin_eq_one_iff hk i w).mp (congrFun (congrFun he i) w),
    fun he ↦ funext fun i ↦ funext fun w ↦ (S.reduction_inclHFin_eq_one_iff hk i w).mpr (he i w)⟩

theorem comap_eq :
    S.principalLevel.comap S.inclHFin = principalLevel 𝔰.κ u ⊓
      (congruenceGL (Ô E ∙ S.piN.val) (fun _ : Unit ↦ 𝔰.k₀)).subgroupOf (U 1) := by
  ext k
  change (∃ g : S.latticeStabilizer, S.reduction g = 1 ∧ g.val = S.inclHFin k) ↔
    k ∈ principalLevel 𝔰.κ u ∧ k.val ∈ congruenceGL (Ô E ∙ S.piN.val) (fun _ : Unit ↦ 𝔰.k₀)
  constructor
  · rintro ⟨⟨g,hg⟩,he,hk⟩
    change g = S.inclHFin k at hk
    subst g
    exact ⟨(reduction_iff S h hm hg).mp he,S.inclHFin_mem_latticeStabilizer_iff.mp hg⟩
  · rintro ⟨ha,hk⟩
    have hg := S.inclHFin_mem_latticeStabilizer_iff.mpr hk
    exact ⟨⟨S.inclHFin k,hg⟩, (reduction_iff S h hm hg).mpr ha,rfl⟩

end Colmez.RankFilling

namespace Colmez.RankFilling
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {𝔰 : Shape} {S : Filling E 𝔰} {ε : ι → ℤˣ}
    {V : Space E ι ε} {e : 𝔰.BesselIndex ≃ ι}

theorem Frame.surjective (B : Frame S V e) : Function.Surjective S.reduction := by
  intro t
  have : IsConjApart (place S) := by
    refine ⟨S.chosenPlaces_injective, fun i j hij ↦ ?_⟩
    exact S.star_notMem_chosenPlaces i.2.prop (show star (place S i) ∈ S.chosenPlaces j.1 by
      rw [hij]; exact j.2.prop)
  obtain ⟨k, -, hk⟩ := exists_reduceFamily_eq (w := place S) (relabel S e t)
  exact ⟨⟨B.finite k.val,(B.integral k.val).mpr k.prop⟩,
    (relabel S e).injective ((B.reduces k).trans hk)⟩

end Colmez.RankFilling
