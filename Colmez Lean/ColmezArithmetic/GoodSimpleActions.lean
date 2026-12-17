import ColmezArithmetic.GoodMatrixRows
import ColmezArithmetic.GoodSingletonRows

/-!
# Unramified row parameters from smooth Teichmüller actions
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good Local.Ordinary MvPowerSeries Tate.FormalInverse

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (e : I ≃ InfinitePlace s.L) (P : Parameters I T p.val)

/-- At an unramified prime the original smooth chart and smooth
action of one primitive residue unit on each factor suffice. -/
def ResidueActions : Prop :=
  (∃ J : Matrix I T ℂ_[p.val], J * jac P.u = 1 ∧ jac P.u * J = 1) ∧
  ∀ i, ∃ ζ : ℂ_[p.val], IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1) ∧
    SmoothAction P (s.rowUnit M B p ι e i ζ)

omit [IsGalois ℚ K] in
theorem unramifiedParameters_of_actions (hp : ¬p.val ∣ a.Q) (ha : SmoothAddition P)
    (H : s.ResidueActions M B p ι e P) : s.UnramifiedParameters M B p ι e P := by
  apply s.unramifiedParameters_of_matrices M B p ι e P ha
  intro i
  obtain ⟨ζ,hζ,hu⟩ := H.2 i
  let d := s.rowSize M B p ι e i
  have hd : ∀ t : Fin (s.rowHeight M B p ι e i), d t ≤ 1 :=
    s.row_card_le_one M B p ι e hp (s.initialRow M B p ι e i) (s.row_counts M B p ι e i)
  have he (t : Fin (s.rowHeight M B p ι e i)) :
      ∃ j, ∀ q ∈ s.frobeniusRow M B p ι e i t.val, j = q := by
    by_cases h : (s.frobeniusRow M B p ι e i t.val).Nonempty
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun q hq => Finset.card_le_one.mp (hd t) j hj q hq⟩
    exact ⟨i,fun q hq => (h ⟨q,hq⟩).elim⟩
  choose f hf using he
  have hs (q : I) : (s.rowUnit M B p ι e i 1 q = 0 ∧ s.rowUnit M B p ι e i ζ q = 0) ∨
      ∃ t : Fin (s.rowHeight M B p ι e i), 0 < d t ∧ s.rowUnit M B p ι e i 1 q = 1 ∧
      s.rowUnit M B p ι e i ζ q = ζ ^ (p.val ^ t.val) ∧ f t = q := by
    by_cases h : ∃ t : Fin (s.rowHeight M B p ι e i), q ∈ s.frobeniusRow M B p ι e i t.val
    · obtain ⟨t,ht⟩ := h
      exact .inr ⟨t,card_pos.mpr ⟨q,ht⟩,
        (s.rowUnit_value M B p ι e i 1 t q ht).trans (one_pow _),
        s.rowUnit_value M B p ι e i ζ t q ht,hf t q ht⟩
    exact .inl (by simp only [rowUnit,dite_eq_right h,and_self])
  obtain ⟨W,L,hL⟩ := singleton_span (jac P.u) hζ (s.rowHeight_pos M B p ι e i) hd f hs
  have h₁ : SmoothAction P 1 := by
    simpa using hu.power 0
  exact ⟨ζ,W,H.1,hζ,hu,h₁,L,hL⟩
end Colmez.ChosenBottom.Stage
