import ColmezArithmetic.LocalShape

/-!
# At every nonterminal prime the local data give the stage entry estimate
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

/-- Beyond the fixed modulus, ordinary integrality alone suffices for
primes above the cutoff. The fixed argument requires no ordinary bound. -/
def LocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    (p.val ∣ a.Q → ∀ r, s.FixedDisc M B p ι e (d.L r) D₀) ∧
    (∀ hp : ¬p.val ∣ a.Q, (∀ r, (d.L r).Ordinary) ∧
      (p.val ≤ Y x → ∀ r, s.GoodFrame M B p ι e (d.L r) hp))

/-- Large-stage conditions independent of the finite embedding or
the choice of marked splitting field. -/
structure LocalRange (Q x : ℕ) : Prop where
  pos : 1 ≤ x
  count : D x * A x = T x
  cutoff : Q ≤ Y x
  dyadic : 2 ≤ ⌈Real.logb 2 (W x ^ 4)⌉₊

open Filter in
theorem eventually_localRange (Q : ℕ) : ∀ᶠ x : ℕ in atTop, LocalRange Q x := by
  filter_upwards [eventually_ge_atTop 1, marks_count,
    tendsto_Y.eventually (eventually_ge_atTop Q), eventually_large_dyadic]
    with x h1 hc hQ hd
  exact ⟨h1, hc, hQ, hd⟩

theorem fixed_estimate (hx : LocalRange a.Q x) (hp : p.val ∣ a.Q)
    (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L)
    (hq : ∀ r, s.LocalShape p e (d.L r))
    (hd : ∀ r, s.FixedDisc M B p ι e (d.L r) D₀) :
    EntryEstimate (s.stageWindow l D₀) p (s.fraction M B p ι)
      (entryLoss a.Q D₀.n x s.f D₀.c p.val) z := by
  have hC := D₀.fixed p.val (Nat.mem_primeFactors.mpr ⟨p.property, hp, a.Q_pos.ne'⟩)
  have hY : p.val ≤ Y x := (Nat.le_of_dvd a.Q_pos hp).trans hx.cutoff
  have hm : (s.stageWindow l D₀).A = (s.sources e).card := by
    rw [s.source_count e hx.count]
    rfl
  refine d.fixed (s.sources e) hm hY hC (by positivity) (s.fraction_nonneg M B p ι)
    (fun r => s.fixed_family M B p ι e _ D₀ hx.pos (hq r) (hd r)) ?_
  rw [entryLoss, ite_eq_left hp, fixedLoss, Fintype.card_congr e, Nat.cast_mul,
    Nat.cast_pow]
  exact le_rfl

theorem good_estimate (hx : LocalRange a.Q x) (hp : ¬p.val ∣ a.Q)
    (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L)
    (hq : ∀ r, s.LocalShape p e (d.L r)) (ho : ∀ r, (d.L r).Ordinary)
    (hg : p.val ≤ Y x → ∀ r, s.GoodFrame M B p ι e (d.L r) hp) :
    EntryEstimate (s.stageWindow l D₀) p (s.fraction M B p ι)
      (entryLoss a.Q D₀.n x s.f D₀.c p.val) z := by
  apply Local.Chain.Regular.estimate
  refine ⟨d, ho, fun hy => ⟨?_⟩⟩
  exact {
    k := ⌈Real.logb 2 (W x ^ 4)⌉₊
    H := Scales.boxes a.Q s.f x
    J := (x : ℝ) ^ 60
    B := (s.f : ℝ) * rankMax x ^ 3
    hk := hx.dyadic
    hH := by unfold Scales.boxes; omega
    hJ := by positivity
    hB := by positivity
    hY := Y_pos x
    marks := s.sources e
    size := by rw [s.source_count e hx.count]; rfl
    S := s.selected M B p ι
    exit := s.exitsAt M B p ι s.w
    indicator := s.fraction_good M B p ι hp
    select := s.mem_selected M B p ι
    target := s.destination M B p ι e
    exits := s.visible M B p ι e
    included := s.selected_visible M B p ι e hp
    collision := s.selected_collision M B p ι e hp hx.count
    short := fun r _ _ _ _ h => (hq r).short _ h
    geometric := fun h r => s.good_family M B p ι e _ hp (hq r) (hg hy r) h
    budget := by rw [entryLoss, ite_eq_right hp]; exact le_rfl
  }

theorem local_estimate (hx : LocalRange a.Q x) (h : s.LocalExpansion M B p ι l D₀ z) :
    EntryEstimate (s.stageWindow l D₀) p (s.fraction M B p ι)
      (entryLoss a.Q D₀.n x s.f D₀.c p.val) z := by
  obtain ⟨d, e, hq, hd, hg⟩ := h
  by_cases hp : p.val ∣ a.Q
  · exact s.fixed_estimate M B p ι l D₀ hx hp d e hq (hd hp)
  · exact s.good_estimate M B p ι l D₀ hx hp d e hq (hg hp).1 (hg hp).2

end Colmez.ChosenBottom.Stage
