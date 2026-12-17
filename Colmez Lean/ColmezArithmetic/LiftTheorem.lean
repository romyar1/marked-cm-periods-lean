import ColmezArithmetic.StageLift
import ColmezArithmetic.KernelTheorem
import ColmezArithmetic.RankResidues
import ColmezArithmetic.ArtinTheory

/-!
# The period and stable height formulas via the Bessel comparison

All the levels, central translations and auxiliary characters are
chosen here. The short-column and rank assertions no longer occur as
hypotheses on the upper map.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Real Classical ComplexOrder
namespace Colmez
namespace ChosenBottom
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod}

namespace Stage
open Scales
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

omit [IsGalois ℚ K] in
def action : s.ScalarAction hx l hc where
  U := s.translations hx l _ _ (s.branch hx l hc).norm (s.branch hx l hc).aux_norm
  places := RankScalar.places l.N (s.branch hx l hc).z
  count := RankScalar.card_places l.terminal.prime l.terminal.stageSplit (s.branch hx l hc).norm
  order := s.translation_pow hx l _ _ (s.branch hx l hc).norm (s.branch hx l hc).aux_norm
  commute := s.translation_commute hx l _ _ (s.branch hx l hc).norm (s.branch hx l hc).aux_norm
  fixed := fun w hw => (s.translation_fixed_eq hx l _ _ (s.branch hx l hc).norm
    (s.branch hx l hc).aux_norm w hw).le
  translation := s.translation_apply hx l _ _ (s.branch hx l hc).norm (s.branch hx l hc).aux_norm

end Stage

def charges (a : ChosenBottom S ((ω.comp j).comp τ)) :=
  Local.Fixed.cost (maximalRealSubfield a.F)

def Lifts (a : ChosenBottom S ((ω.comp j).comp τ)) (P : AbsolutePeriod) : Prop :=
  ∃ U : Finset a.F, ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : Scales.D x * Scales.A x = Scales.T x)
    (ha : Scales.ArchSize a.Q x) (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.Lift hx l hc M P (a.imageBudget a.charges) (s.action hx l hc) U ha

theorem kernels_of_lifts (h : a.Lifts P) : a.Kernels P a.charges := by
  obtain ⟨U, h⟩ := h
  filter_upwards [h, Scales.archSize a.Q_pos, Stage.eventually_half a,
    Stage.decay_range (a := a) U] with x h₀ ha hf hU hx hc s l M
  let : WeilData s.L := s.weil.some.data
  exact ⟨s.levels hx l hc, s.kernel_of_lift hx l hc M P (a.imageBudget a.charges)
    (s.action hx l hc) U (fun _ _ => le_max_right _ _) ha (hf s l) hU
    s.weil.some.j_eq (h₀ hx hc ha s l M)⟩

end ChosenBottom

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

set_option maxHeartbeats 650000 in
/-- The period and height formulas from comparison of the lower
Bessel row with the upper integral, and arithmetic descent of the
finite family of short columns. -/
theorem period_and_height_of_lifts (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (artin : ArtinTheory K)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (artinZ K 0) (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.Lifts (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b P) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -artinZ K 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  apply period_and_height_of_kernels ω j P (artinZ K) hp (artinZ_trivial K)
    (artin.inputs K) B hB hyz windows
  intro T ht b
  exact ⟨_, ChosenBottom.kernels_of_lifts (ω := ω) (j := j) (τ := AlgHom.id ℚ K)
    (S := T) (a := b) (P := P) (input T ht b)⟩

end Colmez
