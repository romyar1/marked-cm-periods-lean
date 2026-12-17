import ColmezArithmetic.RankPairFourier
import ColmezArithmetic.RankRegroupClear
import ColmezArithmetic.StageThetaChain

/-!
# From local shifted vacua to the integral terminal sum

Each pair may use a different index set and displacement family.
An external index selects one such entry at every pair. The scalar
clearing all denominators stays outside the sum, and the resulting
conjugate mass is the explicit bound needed for the upper tensor.
-/
noncomputable section
open New New.Space Fintype New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    [Fact l.N.Prime] (ev : G.Evaluation) {T : ℕ → Type} [∀ j, Fintype (T j)]
    (d : ∀ j, T j → ∀ r, s.EdgeData r) (c : Fin (m x / 2) → ℂ)

def assemble {n : ℕ} (t : ∀ i : Fin n, T i) (r : ℕ) : s.EdgeData r :=
  if h : r/2 < n then d (r/2) (t ⟨r/2,h⟩) r else 0

omit [∀ j, Fintype (T j)] in
theorem assemble_pair (t : ∀ i : Fin (m x / 2), T i) (i : Fin (m x / 2)) :
    s.vacuumPair hx l hc (assemble d t) i = s.vacuumPair hx l hc (d i (t i)) i := by
  have h₀ : 2 * i.val / 2 = i.val := by omega
  have h₁ : (2 * i.val + 1) / 2 = i.val := by omega
  have he (r : ℕ) (hr : r / 2 = i.val) : assemble d t r = d i (t i) r := by
    have hl : r / 2 < m x / 2 := hr.trans_lt i.isLt
    rw [assemble,dite_eq_left hl]
    exact congrArg (fun k : Fin (m x / 2) ↦ d k (t k) r) (show (⟨r / 2,hl⟩ : Fin (m x / 2)) = i from Fin.ext hr)
  rw [vacuumPair,vacuumPair,he _ h₀,he _ h₁]

set_option maxHeartbeats 1300000 in
theorem tensor_of_vacua (h : ∀ i : Fin (m x / 2),
    G.VacuumExpansion ev i (fun t ↦ s.vacuumPair hx l hc (d i t) i) (c i)) :
    ∃ w : (∀ i : Fin (m x / 2), T i) → ℂ,
      (∀ t, IsIntegral ℤ (w t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (w t)‖ ≤
        ((l.p₀*l.p₁ : ℕ) : ℝ) ^ (3 * s.f * m x * rankMax x ^ 2)) ∧
      G.tensorSum (G.pairTensor (G.evaluated ev)) =
        ((∏ i, c i) * (((((l.p₀*l.p₁)^s.f)^(rankMax x ^ 2) : ℕ) : ℂ)^(2*m x))⁻¹) •
          s.translatedSum hx l hc w (assemble d) := by
  let Z := ((l.p₀*l.p₁)^s.f)^(rankMax x ^ 2)
  have hz : 0 < Z := Nat.pow_pos (Nat.pow_pos (Nat.mul_pos l.first.prime.pos l.second.prime.pos))
  have hu : card G.ResidueTuples ≤ Z ^ (s.diagram hx).m := by
    rw [(s.grid hx).1]
    have hcard := G.card_residueTuples
    simp only [Rows,card_fin] at hcard
    exact hcard.trans (Nat.pow_le_pow_right hz (Nat.sub_le _ _))
  let f := fun (j : ℕ) (t : T j) ↦ s.vacuumPair hx l hc (d j t) j
  let F := fun (t : ∀ j : Fin (m x / 2), T j) ↦ s.vacuumPair hx l hc (assemble d t)
  obtain ⟨w,hw,hm,he⟩ := regroup_clear s.EdgeData (s.pairingLength hx) hz hu
    (fun u ↦ G.evaluated ev (G.classes u)) f F (fun t i ↦ assemble_pair (hx := hx) (l := l)
      (hc := hc) d t i) c (fun u i ↦ G.expansion_of_vacua ev i (f i) (c i)
        (by have := (half_edges hx).1; omega) (h i) u)
  refine ⟨w,hw,fun σ ↦ (hm σ).trans_eq ?_,?_⟩
  · rw [(s.grid hx).1]
    unfold Z
    rw [Nat.cast_pow,Nat.cast_pow]
    exact translation_exponent _ _ _ _
  rw [G.pair_sum]
  refine he.trans ?_
  have hpow : (2 * (s.diagram hx).m) = 2 * m x := by rw [(s.grid hx).1]
  rw [hpow]
  rfl

end Colmez.ChosenBottom.Stage.GradedRow
