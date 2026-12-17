import Colmez.Criterion
import ColmezArithmetic.Main

/-! # A normalized class functional is determined on the balanced part by the marks -/
noncomputable section
open NumberField SharedLean.CM Finset
open scoped Classical ComplexOrder
namespace Colmez
variable {G : Type*} [Group G] [Fintype G]

theorem agree_at_marks (c : Conjugation G) {P Q : Functional G} (h1 : P 1 = Q 1)
    (hm : ∀ S : c.CMType, 1 ∈ S.val →
      P (marked S.val (1 : G)) = Q (marked S.val (1 : G)))
    {u : G → ℂ} (hc : IsClass u) (hb : c.Balanced u) : P u = Q u := by
  have h0 : (P - Q) 1 = 0 := sub_eq_zero.mpr h1
  have hm' (S : c.CMType) (hs : 1 ∈ S.val) : (P - Q) (marked S.val (1 : G)) = 0 :=
    sub_eq_zero.mpr (hm S hs)
  have hav : AverageZero c (P - Q) := by
    apply sum_eq_zero
    intro S _
    rw [total,map_sum]
    apply sum_eq_zero
    intro g hg
    rw [← marked_rebase c S g]
    apply hm'
    change 1 * g ∈ S.val
    rw [one_mul]
    exact (mem_filter.mp hg).2
  exact sub_eq_zero.mp (oneSign_vanish c (P - Q) h0 hav
    (fun S hs => (hm' S hs).ge) hc hb)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

theorem agree_at_types (η : K →ₐ[ℚ] ℂ) {P Q : Functional (K ≃ₐ[ℚ] K)} (h1 : P 1 = Q 1)
    (hm : ∀ S : EmbeddingType K, η ∈ S.val → P (markedAt η S) = Q (markedAt η S))
    {u : (K ≃ₐ[ℚ] K) → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    P u = Q u := by
  refine agree_at_marks (conjugation K) h1 ?_ hc hb
  intro T ht
  obtain ⟨S,rfl⟩ := (typeEquiv K η).surjective T
  exact hm S ((typeEquiv_mem_one K η S).mp ht)

end Colmez
