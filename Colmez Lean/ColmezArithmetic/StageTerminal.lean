import ColmezArithmetic.TerminalWeights
import ColmezArithmetic.StageColumns

/-!
# The terminal charge with its source multiplicity

The coordinate divisibilities below use the weights of the actual
source tableaux. The class type and the coefficient DVR are arbitrary.
-/
noncomputable section
open New NumberField SharedLean.CM Finset Matrix IsDiscreteValuationRing
open scoped Classical Matrix
namespace Colmez
namespace Scales

theorem half_edges {x : ℕ} (hx : 8 ≤ x) :
    2 * (m x / 2) = m x ∧ 0 < m x / 2 := by
  obtain ⟨r, hr⟩ : Odd (R x) := (show Odd (3 : ℕ) by decide).pow
  have hk := (half_ranks hx).1
  have hb := (k_bounds (by omega : 4 ≤ x)).1
  have hm := m_pos x
  unfold k at hk hb
  omega

end Scales

namespace ChosenBottom.Stage
open Scales
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (D : Budget a)

abbrev BasisIndex (C : Type) := C × WeylIndex (Rows x 0) (s.diagram hx).input

theorem row_zero : Fintype.card (Rows x 0) = k x := by simp [Rows]

theorem basis_degree (h : Scales.D x * Scales.A x = T x) (C : Type) [Fintype C]
    (u : Rows x 0) :
    k x * (∑ i : s.BasisIndex hx C, (s.diagram hx).classWeight i u) =
      Fintype.card (s.BasisIndex hx C) * (Scales.A x * Scales.a a.Q x) := by
  have he : (s.diagram hx).k = k x := (half_ranks hx).1
  have hw := (s.diagram hx).class_degree C ((row_zero (x := x)).trans he.symm) u
  rw [he, show (s.diagram hx).marks = s.long from rfl, s.long_card h] at hw
  exact hw

variable [IsGalois ℚ K] {R' H F Y C Z L : Type}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [CharZero R']
    [AddCommGroup H] [Module R' H] [AddCommGroup F] [Module R' F]
    [Fintype C] [Fintype Z] [Field L] {r : ℕ}

theorem terminal_of_tableaux (h : Scales.D x * Scales.A x = T x)
    (c : L →+* L) (G : Matrix Z Z L) (V : Matrix Z (Fin r) L)
    (φ : R' →+* PadicAlgCl (s.terminal l).val) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ y : R', y ≠ 0 → ‖φ y‖ = Real.exp (-((addVal R' y).toNat : ℝ) * δ))
    (f₀ : H →ₗ[R'] F) (U : Module.End R' F) (P Q : Submodule R' F)
    (hf : ∀ z, f₀ z ∈ Q) (hU : ∀ z ∈ P, U z ∈ Q)
    (u : s.BasisIndex hx C → Q →ₗ[R'] R') (j₀ : Rows x 0)
    (hh : ∀ z : Q, (∀ i, (l.N : R') ^ (s.diagram hx).classWeight i j₀ ∣ u i z) → (z : F) ∈ P)
    (e : H → Y → PadicAlgCl (s.terminal l).val)
    (hexp : ∀ z, (U ^ (m x / 2)) (f₀ z) ∈ P → ∀ y,
      Nonempty (DirectExpansion (s.terminal l).val (m x / 2) s.f (b a.Q x) (e z y)))
    (heval : ∀ ι : L →+* PadicAlgCl (s.terminal l).val, ∃ (W : Matrix Z Z L)
        (g₁ g₂ : (Fin r → R') →ₗ[R'] H) (y₁ y₂ : Z → Y),
      (W.map c)ᵀ * G * W = G ∧
      (∀ z i, ((W * V).map (ι.comp c) *ᵥ (φ ∘ z)) i = e (g₁ z) (y₁ i)) ∧
      (∀ z i, ((W * V).map ι *ᵥ (φ ∘ z)) i = e (g₂ z) (y₂ i))) :
    TerminalClearing c G V (s.terminal l) (s.stageWindow l D).charge
      (Fintype.card (s.BasisIndex hx C) * (s.stageWindow l D).charge) := by
  have hA : Scales.A x ≤ s.f := by rw [← s.long_card h]; exact card_le_univ _
  have hx' : x ≤ Fintype.card (Rows x 0) := by rw [row_zero]; exact (k_bounds (by omega)).1
  have hn : Fintype.card (Rows x 0) = (s.diagram hx).k :=
    (row_zero (x := x)).trans (half_ranks hx).1.symm
  have hw (i : s.BasisIndex hx C) :
      ∑ j, (s.diagram hx).classWeight i j = Scales.A x * (x * b a.Q x) := by
    rw [← s.long_card h]
    exact (s.diagram hx).weight_sum hn i.2
  have ht := TerminalClearing.of_direct c G V (s.terminal l) φ hδ hφ f₀ U P Q hf hU u
    (s.diagram hx).classWeight j₀ (half_edges hx).2 hA hx' hw
    (fun j => (s.diagram hx).class_permutation j j₀) hh e hexp heval
  have he : (2 : ℝ) * ↑(m x / 2) = ↑(m x) := by exact_mod_cast (half_edges hx).1
  rw [he] at ht
  exact ht

end ChosenBottom.Stage
end Colmez
