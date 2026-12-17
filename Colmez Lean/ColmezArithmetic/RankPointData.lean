import ColmezArithmetic.RankFillingData
import ColmezArithmetic.RankStageSign

/-!
# Coordinates and constants of the marked initial point

The compact coordinates are ordered so the exceptional row is
precisely the row used in the level. The remaining basis vectors
form the string. The inverse auxiliary norm gives the specified
generic character for the selected skew element.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

def compactOrder : Fin (k x-1) ⊕ Unit ≃ Rows x 0 :=
  let e : Fin (k x-1) ⊕ Unit ≃ Rows x 0 := Fintype.equivOfCardEq (by
    have := (k_bounds (by omega : 4 ≤ x)).1
    simp [Rows]
    omega)
  e.trans (Equiv.swap (e (.inr ())) (s.distinguishedRow hx 0))

theorem compactOrder_last : s.compactOrder hx (.inr ()) = s.distinguishedRow hx 0 := by
  simp [compactOrder]

def gradedOrder : Rows x 0 ⊕ Fin (m x - 1) ≃ InitialRows x :=
  Fintype.equivOfCardEq (by
    change Fintype.card (Rows x 0 ⊕ Fin (m x - 1)) = Fintype.card (Start (k x) (m x))
    rw [start_card]
    have := (k_bounds (le_trans (by decide : 4 ≤ 8) hx)).1
    have := m_pos x
    simp [Rows]
    omega)

abbrev InitialPlaces := Σ i : Fin 2, l.halves (s.branch hx l hc).aux i
abbrev initialPlace (p : s.InitialPlaces hx l hc) : FinPlace s.L := p.2.val

theorem initialApart : IsConjApart (s.initialPlace hx l hc) := by
  refine ⟨l.halves_inj, fun i j hij ↦ ?_⟩
  exact l.halves_away (s.branch hx l hc).aux_norm i.2.prop (j := j.1)
    (show star (s.initialPlace hx l hc i) ∈ l.halves (s.branch hx l hc).aux j.1 by
      rw [hij]; exact j.2.prop)

theorem initialFinite : Finite (s.InitialPlaces hx l hc) := by
  have (i : Fin 2) : Finite (l.halves (s.branch hx l hc).aux i) :=
    Finite.of_equiv (InfinitePlace s.L) (Classical.choice (l.halves_equiv (s.branch hx l hc).aux_norm i))
  infer_instance

def initialConstant : {c : s.L // c ≠ 0 ∧ star c = c} :=
  ⟨(↑(l.p₀ * l.p₁ : ℕ) : s.L)⁻¹, inv_ne_zero (Nat.cast_ne_zero.mpr
    (Nat.mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero)), by simp⟩

variable [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y) (h : a.FillingRoom x)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

theorem fillingData_generic (hg : F.genericConst = s.initialConstant l) :
    let D₀ := s.fillingData hx l hc h B
    WeilData.j * (s.fillingGrading hx l Y F D₀ rfl).genericConst.val =
      -(D₀.M * D₀.deltaE : s.L)⁻¹ := by
  change WeilData.j * F.genericConst.val = -(↑(l.p₀ * l.p₁ : ℕ) * (-(WeilData.j : s.L)⁻¹))⁻¹
  rw [hg]
  simp [initialConstant, mul_comm]

end Colmez.ChosenBottom.Stage
