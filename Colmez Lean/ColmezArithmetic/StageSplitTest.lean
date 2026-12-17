import ColmezArithmetic.TerminalSplitTest
import ColmezArithmetic.StageRank

/-!
# Terminal readings at the source level

The two lists share the rational change of representatives. Each
has a separate source test over its own valuation ring. The degree
calculation and the operator iteration supply the entire numerical cost.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
attribute [local instance] LevelsData.classes
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l)
    {Z L : Type} [Fintype Z] [Field L] {r : ℕ}
    (c : L →+* L) (G : Matrix Z Z L) (V : Matrix Z (Fin r) L)

def SplitReading (W : Matrix Z (Fin r) (PadicAlgCl (s.terminal l).val)) : Prop :=
  SplitTest (d.L 0) (s.diagram hx).input W (m x / 2) s.f (b a.Q x)

def SplitLists : Prop :=
  ∀ ρ : L →+* PadicAlgCl (s.terminal l).val, ∃ U : Matrix Z Z L, (U.map c)ᵀ * G * U = G ∧
    s.SplitReading hx l d ((U * V).map (ρ.comp c)) ∧ s.SplitReading hx l d ((U * V).map ρ)

omit [Fintype Z] in
theorem splitReading_charge (hc : D x * A x = T x)
    (W : Matrix Z (Fin r) (PadicAlgCl (s.terminal l).val)) (hw : s.SplitReading hx l d W) :
    Charge (s.dimension hx l d) (m x / 2) s.f (b a.Q x) W := by
  have hA : Scales.A x ≤ s.f := by rw [← s.long_card hc]; exact card_le_univ _
  have hx' : x ≤ Fintype.card (Rows x 0) := by rw [row_zero]; exact (k_bounds (by omega)).1
  have hn : Fintype.card (Rows x 0) = (s.diagram hx).k :=
    (row_zero (x := x)).trans (half_ranks hx).1.symm
  have hd (q : WeylIndex (Rows x 0) (s.diagram hx).input) :
      ∑ j, Arch.weight q j = Scales.A x * (x * b a.Q x) := by
    rw [← s.long_card hc]
    exact (s.diagram hx).weight_sum hn q
  exact split_charge (d.L 0) (s.diagram hx).input W (half_edges hx).2 hA hx' hd hw

variable [IsGalois ℚ K]

theorem splitLists_clearing (D₀ : Budget a) (hc : D x * A x = T x) (h : s.SplitLists hx l d c G V) :
    TerminalClearing c G V (s.terminal l) (s.stageWindow l D₀).charge
      (s.dimension hx l d * (s.stageWindow l D₀).charge) := by
  intro ρ
  obtain ⟨U,hU,h₁,h₂⟩ := h ρ
  have hm : (2 : ℝ) * ↑(m x / 2) = ↑(m x) := by exact_mod_cast (half_edges hx).1
  have ha := s.splitReading_charge hx l d hc _ h₁
  have hb := s.splitReading_charge hx l d hc _ h₂
  unfold Charge at ha hb
  rw [hm] at ha hb
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  exact ⟨U,A,B,hU,hA,hB,ha,hb⟩

end Colmez.ChosenBottom.Stage
