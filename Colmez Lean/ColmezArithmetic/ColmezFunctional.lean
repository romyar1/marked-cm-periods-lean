import ColmezArithmetic.PairIdentity
import ColmezArithmetic.IntrinsicCriterion

/-!
# The period theorem with the two orders of the period ratio as definition

For each CM type containing the chosen embedding it suffices to
use one pair of rational trace-dual Betti generators and one pair
of nonzero algebraic multiples of the two classes. No value of
the functional, even on the trivial character, is prescribed.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {η : K →ₐ[ℚ] ℂ} {P : Functional (K ≃ₐ[ℚ] K)}

def SatisfiesPeriodIdentities (η : K →ₐ[ℚ] ℂ) (P : Functional (K ≃ₐ[ℚ] K)) : Prop :=
  ∀ T : EmbeddingType K, η ∈ T.val →
    ∃ (A : CMModel η T) (i : Fin A.n) (b : A.Betti) (C : b.Comparison) (x y : A.Lˣ),
      A.Compatible ∧ A.τ i = AlgHom.id ℚ K ∧ b.IsRational ∧ C.PairIdentity i x y P

theorem periodIdentities_iff : SatisfiesPeriodIdentities η P ↔ RepresentsPeriods η P := by
  constructor
  · intro h
    have eq (T : EmbeddingType K) (ht : η ∈ T.val) :
        P 1 = (Real.log (2 * π) : ℂ) ∧ P (markedAt η T) = markedPeriod T η := by
      obtain ⟨A,i,b,C,x,y,ha,hi,_,hs⟩ := h T ht
      have he := (C.pair_iff i x y ha P).mp hs
      rw [hi] at he
      rw [markedAt_split]
      exact he
    obtain ⟨T,_,ht,_⟩ := opposite_marked_types η
    exact ⟨(eq T ht).1,fun S hs => (eq S hs).2⟩
  · intro h T ht
    obtain ⟨A,_,ha⟩ := compatible_models K K η T (AlgHom.id ℚ K)
    have hm : AlgHom.id ℚ K ∈ Set.range A.τ := by rw [A.covers]; exact ht
    obtain ⟨i,hi⟩ := hm
    obtain ⟨b,hb⟩ := A.exists_rational_betti ha.1
    obtain ⟨C⟩ := b.has_comparison
    refine ⟨A,i,b,C,1,1,ha,hi,hb,(C.pair_iff i 1 1 ha P).mpr ⟨h.1,?_⟩⟩
    rw [hi,← markedAt_split]
    exact h.2 T ht

theorem SatisfiesPeriodIdentities.unique {Q : Functional (K ≃ₐ[ℚ] K)}
    (hp : SatisfiesPeriodIdentities η P) (hq : SatisfiesPeriodIdentities η Q)
    {u : (K ≃ₐ[ℚ] K) → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) : P u = Q u :=
  (periodIdentities_iff.mp hp).unique (periodIdentities_iff.mp hq) hc hb

theorem colmez_period_theorem (η : K →ₐ[ℚ] ℂ) (avg : YuanZhang K) :
    (∃ P : Functional (K ≃ₐ[ℚ] K), SatisfiesPeriodIdentities η P) ∧
      ∀ P : Functional (K ≃ₐ[ℚ] K), SatisfiesPeriodIdentities η P →
        ∀ u : (K ≃ₐ[ℚ] K) → ℂ, IsClass u → (conjugation K).Balanced u →
          P u = artinZ K 0 (dual u) := by
  simp only [periodIdentities_iff]
  exact finite_period_theorem η ((meanFormula_iff_upperBound K).mp ((yuanZhang_iff K).mp avg))

end Colmez
