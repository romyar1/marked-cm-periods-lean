import ColmezArithmetic.TerminalClassSum

/-!
# Gluing on finite sums of pure tensors

Evaluation and the adapted gauge are linear. A single class sum of
the whole direct tensor is enough. In particular, the summands need
not individually be invariant under the integrated levels.
-/
noncomputable section
namespace Colmez.Terminal

variable {N t f b : ℕ} [Fact N.Prime] {J : Type} {y z : J → PadicAlgCl N}

def ClassSum.glued (w : ClassSum N t f b y) (ρ : ℂ →+* PadicAlgCl N)
    (d γ : ℕ → ℂ) (r : ℕ → ℕ)
    (hd : ∀ j < t, ‖ρ (d j)‖ ≤ (N : ℝ) ^ (2 * f * b))
    (hγ : ∀ i < 2 * t, ‖ρ (γ i)‖ ≤ 1)
    (hz : z = ρ (glueScalar N t f r d γ) • y) : DirectFamily N t f b z where
  X := w.X
  terms := w.terms
  width := w.width
  width_le := w.width_le
  ψ := w.ψ
  nontrivial := w.nontrivial
  integral := w.integral
  column := w.column
  last := w.last
  lift := w.lift
  vacuum := w.vacuum
  coeff := w.coeff
  coeff_le := w.coeff_le
  pairScalar := ρ ∘ d
  pair_le := hd
  γ := ρ ∘ γ
  gamma_le := hγ
  middleRank := r
  identity := by
    rw [hz,← w.identity]
    simp only [glueScalar,map_prod,map_mul,map_natCast,Function.comp_apply]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Z : Type} [Fintype Z]

theorem sum_glue (c : ℂ) (a : Z → ℂ) (u v : Z → V) (he : ∀ j, u j = c • v j) :
    (∑ j, a j • u j) = c • ∑ j, a j • v j := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [he,smul_comm]

theorem eval_glue (ρ : ℂ →+* PadicAlgCl N) (ev : V →ₗ[ℂ] (J → ℂ))
    (G : (J → PadicAlgCl N) →ₗ[PadicAlgCl N] (J → PadicAlgCl N))
    {c : ℂ} {u v : V} (he : u = c • v) :
    G (ρ ∘ ev u) = ρ c • G (ρ ∘ ev v) := by
  rw [he,map_smul,← map_smul G]
  apply congrArg G
  funext j
  simp

end Colmez.Terminal
