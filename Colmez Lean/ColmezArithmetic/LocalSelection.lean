import ColmezArithmetic.LocalTargets

/-!
# The finite selected exits on the actual stage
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

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

def sources : Finset I := s.long.map e.symm.toEmbedding

omit [Fintype I] [DecidableEq I] [IsGalois ℚ K] in
theorem mem_sources (i : I) : i ∈ s.sources e ↔ e i ∈ s.long := by
  simp [sources]

omit [Fintype I] [DecidableEq I] [IsGalois ℚ K] in
theorem source_count (hc : D x * A x = T x) : (s.sources e).card = A x := by
  rw [sources, card_map, s.long_card hc]

/-- Select all positive exits which are strictly below the cutoff. -/
def selected : Finset ℕ :=
  (Ioc 0 (Nat.log p.val (Y x))).filter fun l =>
    s.exitsAt M B p ι s.w l ∧ p.val ^ l < Y x

omit [IsGalois ℚ K] in
theorem mem_selected (l : ℕ) :
    l ∈ s.selected M B p ι ↔ 0 < l ∧ s.exitsAt M B p ι s.w l ∧ p.val ^ l < Y x := by
  rw [selected, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, Nat.le_log_of_pow_le p.property.one_lt h.2.2.le⟩, h.2⟩⟩

/-- Include the exits of every degree that can affect a jet through
the box bound, together with every exit used in the saving. -/
def visible (i : I) : Finset ℕ :=
  (Ioc 0 (Nat.log p.val (max (Y x) (Scales.boxes a.Q s.f x)))).filter fun l =>
    s.exitsAt M B p ι (e i) l

def destination (i : I) (l : ℕ) : I := e.symm (s.targetAt M B p ι (e i) l)

def Separated : Prop := ∀ i ∈ s.sources e, ∀ l ∈ s.selected M B p ι,
    s.destination M B p ι e i l ∉ s.sources e

omit [Fintype I] [DecidableEq I] in
theorem selected_exit (hp : ¬p.val ∣ a.Q) {i : I} (hi : i ∈ s.sources e)
    {l : ℕ} (hl : l ∈ s.selected M B p ι) : s.exitsAt M B p ι (e i) l :=
  (s.exit_long M B p ι hp ((s.mem_sources e i).mp hi) l).mpr
    ((s.mem_selected M B p ι l).mp hl).2.1

omit [Fintype I] [DecidableEq I] in
theorem selected_visible (hp : ¬p.val ∣ a.Q) (i : I) (hi : i ∈ s.sources e) :
    s.selected M B p ι ⊆ s.visible M B p ι e i := by
  intro l hl
  have h := (s.mem_selected M B p ι l).mp hl
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1, Nat.le_log_of_pow_le p.property.one_lt
    (h.2.2.le.trans (le_max_left _ _))⟩, s.selected_exit M B p ι e hp hi hl⟩

omit [Fintype I] [DecidableEq I] in
theorem selected_collision (hp : ¬p.val ∣ a.Q) (hc : D x * A x = T x) :
    ∀ i ∈ s.sources e, ∀ l ∈ s.selected M B p ι,
      s.destination M B p ι e i l ∈ s.sources e → D x ∣ p.val ^ l + 1 := by
  intro i hi l hl ht
  apply s.long_collision M B p ι hp hc ((s.mem_sources e i).mp hi)
    (s.selected_exit M B p ι e hp hi hl)
  simpa only [destination, e.apply_symm_apply] using (s.mem_sources e _).mp ht

def plan (hp : ¬p.val ∣ a.Q) (h : s.Separated M B p ι e) : Local.ExitPlan I :=
  ⟨s.sources e, s.selected M B p ι, s.destination M B p ι e, s.visible M B p ι e,
    s.selected_visible M B p ι e hp, h⟩

omit [Fintype I] [DecidableEq I] in
theorem plan_scale (hp : ¬p.val ∣ a.Q) (h : s.Separated M B p ι e)
    (t : I → ℂ_[p.val]) (ht : ∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) :
    (s.plan M B p ι e hp h).ScaleBound p.val t := by
  apply Local.ExitPlan.scaleBound_of_mass _
    (fun i => 1 / (p.val - 1 : ℝ) - s.radius M B p ι (e i))
  · intro i
    apply s.exit_mass M B p ι hp (e i) (s.visible M B p ι e i)
    intro l hl
    exact ⟨(mem_Ioc.mp (mem_filter.mp hl).1).1, (mem_filter.mp hl).2⟩
  · intro i
    rw [ht, sub_sub_cancel]

end Colmez.ChosenBottom.Stage
