import ColmezArithmetic.SumHeight
import SharedLean.CM.PairedMarks
import SharedLean.CM.TwoHosts

/-!
# Recovering a stabilizer identity from an averaged height

A zero sum over types gives vanishing at each mark separately by
nonnegativity. Two types through the same mark, opposite elsewhere,
then isolate the signed indicator of its stabilizer.
-/
noncomputable section
open NumberField SharedLean.CM Finset
open scoped Classical ComplexOrder
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)

omit [IsCMField E] in
theorem zero_at_mark (η : K →ₐ[ℚ] ℂ) (L : Functional G)
    (h : ∑ S : EmbeddingType E, L (total (splitType η S)) = 0)
    (hn : ∀ (S : EmbeddingType E) (τ : E →ₐ[ℚ] K), τ ∈ splitType η S →
      0 ≤ L (marked (splitType η S) τ))
    (S : EmbeddingType E) {τ : E →ₐ[ℚ] K} (ht : τ ∈ splitType η S) :
    L (marked (splitType η S) τ) = 0 := by
  have hp (T : EmbeddingType E) (t : E →ₐ[ℚ] K) (he : t ∈ univ.filter (· ∈ splitType η T)) :
      0 ≤ L (marked (splitType η T) t) := hn T t (mem_filter.mp he).2
  have hh (T : EmbeddingType E) (_ : T ∈ univ) : 0 ≤ L (total (splitType η T)) := by
    rw [total,map_sum]
    exact sum_nonneg (hp T)
  have he := (sum_eq_zero_iff_of_nonneg hh).mp h S (mem_univ S)
  rw [total,map_sum] at he
  exact (sum_eq_zero_iff_of_nonneg (hp S)).mp he τ (mem_filter.mpr ⟨mem_univ _,ht⟩)

variable [IsCMField K] (η : K →ₐ[ℚ] ℂ) (ρ : E →ₐ[ℚ] K)

omit [IsCMField E] in
theorem move_label (τ : E →ₐ[ℚ] K) :
    η.comp ((conjugation K).val • τ) = bar E (η.comp τ) :=
  AlgHom.ext fun x => IsCMField.complexEmbedding_complexConj K η.toRingHom (τ x)

theorem stabilizer_not_conj : (conjugation K).val ∉ MulAction.stabilizer G ρ := by
  intro h
  exact bar_moves ((IsAlgClosed.lift : K →ₐ[ℚ] ℂ).comp ρ)
    ((move_label (IsAlgClosed.lift : K →ₐ[ℚ] ℂ) ρ).symm.trans
      (congrArg _ (MulAction.mem_stabilizer_iff.mp h)))

omit [IsCMField E] [IsCMField K] in
theorem mark_stabilizer (g : G) :
    η.comp (g • ρ) = η.comp ρ ↔ g ∈ MulAction.stabilizer G ρ := by
  rw [MulAction.mem_stabilizer_iff]
  exact ⟨fun h => AlgHom.ext fun z => η.injective (AlgHom.congr_fun h z),congrArg _⟩

omit [IsCMField E] in
theorem mark_stabilizer_bar (g : G) :
    η.comp (g • ρ) = bar E (η.comp ρ) ↔ (conjugation K).val * g ∈ MulAction.stabilizer G ρ := by
  rw [← mark_stabilizer η,mul_smul,move_label]
  exact ⟨fun h => by rw [h,bar_twice],fun h => by rw [← h,bar_twice]⟩

set_option maxHeartbeats 1000000 in
theorem zero_host (L : Functional G) (h1 : L 1 = 0)
    (h : ∑ S : EmbeddingType E, L (total (splitType η S)) = 0)
    (hn : ∀ (S : EmbeddingType E) (τ : E →ₐ[ℚ] K), τ ∈ splitType η S →
      0 ≤ L (marked (splitType η S) τ)) :
    L (av (hostDifference (conjugation K) (MulAction.stabilizer G ρ))) = 0 := by
  obtain ⟨S,T,hs,ht,hpair⟩ := opposite_marked_types (η.comp ρ)
  have he : (markedRaw (splitType η S) ρ : G → ℂ) + markedRaw (splitType η T) ρ =
      1 + hostDifference (conjugation K) (MulAction.stabilizer G ρ) := by
    funext g
    change ind S.val (η.comp (g • ρ)) + ind T.val (η.comp (g • ρ)) = _
    rw [hpair]
    simp only [hostDifference,Pi.add_apply,Pi.sub_apply,Pi.one_apply,ind,
      Set.mem_singleton_iff,Set.mem_ofPred_eq,mark_stabilizer,mark_stabilizer_bar,SetLike.mem_coe]
    split_ifs <;> rfl
  have hz := congrArg (fun f => L (av f)) he
  simp only [map_add,av_one,h1,zero_add] at hz
  rw [← marked,← marked,zero_at_mark η L h hn S (τ := ρ) hs,
    zero_at_mark η L h hn T (τ := ρ) ht,zero_add] at hz
  exact hz.symm

end Colmez
