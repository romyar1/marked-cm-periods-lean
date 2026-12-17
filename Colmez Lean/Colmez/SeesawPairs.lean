import Colmez.TraceKernel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Unrestricted double lifts and split vanishing (§6.5–6.6)

The index `j` in this file counts *pairs* of arrows. The outer arguments
`ξ` and `y` are arbitrary real and finite tuples. The pair evaluation holds
before a trace condition or a support condition is imposed. The latter
argument uses the scalar at just one place at a time.
-/

noncomputable section

open Module
open scoped InnerProductSpace
open Colmez.TraceKernel

namespace Colmez.Seesaw

variable {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {X Y ι : Type*} (L : ∀ j, Y → V j →ₗ[ℂ] V (j+1))

/-- The definite composite evaluated on the tuple of finite data. -/
def chain (y : Y) : (j : ℕ) → V 0 →ₗ[ℂ] V j
  | 0 => LinearMap.id
  | j+1 => (L j y).comp (chain y j)

section Unrestricted

variable {A H : ℕ → Type*}
    (W : ∀ j, X → Y → V 0 → H j → ℂ)
    (coeff : ∀ j, A j → V j →ₗ[ℂ] (H j → ℂ))

/-- A double lift takes an incoming coefficient to an outgoing coefficient.
Its *real* covector is chosen uniformly in all finite data and all forms.
The conclusion gives a single real covector at every even stage, also
uniform in both arguments. Here `H j` parametrizes the Bessel group. -/
theorem pair_evaluation {m : ℕ} (a₀ : X → A 0)
    (h₀ : ∀ ξ y φ, W 0 ξ y φ = coeff 0 (a₀ ξ) φ)
    (unfoldPair : ∀ j, X → Y → (H j → ℂ) → (H (j+1) → ℂ))
    (hstep : ∀ j < m, ∀ ξ y φ,
      W (j+1) ξ y φ = unfoldPair j ξ y (W j ξ y φ))
    (heval : ∀ j < m, ∀ ξ a, ∃ b, ∀ y v,
      unfoldPair j ξ y (coeff j a v) = coeff (j+1) b (L j y v)) :
    ∀ j ≤ m, ∀ ξ, ∃ a, ∀ y φ, W j ξ y φ = coeff j a (chain L y j φ) := by
  intro j hj ξ
  induction j with
  | zero => exact ⟨a₀ ξ, fun y φ ↦ h₀ ξ y φ⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := heval j hj ξ a
    refine ⟨b, fun y φ ↦ ?_⟩
    rw [hstep j hj, ha, hb, chain, LinearMap.comp_apply]

/-- At the last pair the compact branching identity supplies a scalar that
depends on the real covector only. All forms and tests remain unrestricted. -/
theorem terminal_pairing {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {m : ℕ} (branch : V m →ₗ[ℂ] Z) (period : (H m → ℂ) → Z → ℂ)
    (heval : ∀ ξ, ∃ a, ∀ y φ, W m ξ y φ = coeff m a (chain L y m φ))
    (hbranch : ∀ a, ∃ c : ℂ, ∀ v z, period (coeff m a v) z = c * ⟪z, branch v⟫_ℂ) :
    ∃ a : X → ℂ, ∀ ξ y φ z, period (W m ξ y φ) z = a ξ * ⟪z, branch (chain L y m φ)⟫_ℂ := by
  refine ⟨fun ξ ↦ (hbranch (heval ξ).choose).choose, fun ξ y φ z ↦ ?_⟩
  rw [(heval ξ).choose_spec y φ]
  exact (hbranch (heval ξ).choose).choose_spec _ _

end Unrestricted

section Support

variable (T : ∀ j, ι → Module.End ℂ (V j))

/-- Move a common scalar translation through every preceding pair. -/
theorem chain_equivariant (y : Y) (i : ι) (j : ℕ)
    (he : ∀ k < j, ∀ v, L k y (T k i v) = T (k+1) i (L k y v)) (φ : V 0) :
    chain L y j (T 0 i φ) = T j i (chain L y j φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chain, LinearMap.comp_apply, LinearMap.comp_apply,
      ih (fun k hk ↦ he k (by omega)), he j (by omega)]

/-- Once the last outgoing scalar fixes the evaluated tensor, the whole
composite kills the simultaneous trace kernel. No integrality or bound on
the finite tuple `y` is required. -/
theorem split_vanishing {n : ℕ} (hn : 0 < n) (s : Finset ι) (i : ι) (hi : i ∈ s)
    (ht : T 0 i ^ n = 1) (y : Y) (j : ℕ)
    (he : ∀ k < j+1, ∀ v, L k y (T k i v) = T (k+1) i (L k y v))
    (hfix : ∀ v, T (j+1) i (L j y v) = L j y v)
    {φ : V 0} (hφ : φ ∈ source n (T 0) s) : chain L y (j+1) φ = 0 := by
  have hm := map_difference (K := ℂ) (n := n) (by exact_mod_cast hn.ne') ht ⊤
    (fun _ _ ↦ Submodule.mem_top)
  have hs : φ ∈ (⊤ : Submodule ℂ (V 0)).map (1 - T 0 i) := by
    rw [hm]
    exact ⟨Submodule.mem_top, mem_source.mp hφ i hi⟩
  obtain ⟨v, _, rfl⟩ := hs
  change chain L y (j+1) (v - T 0 i v) = 0
  rw [map_sub, chain_equivariant L T y i _ he, chain, LinearMap.comp_apply,
    hfix, sub_self]

/-- Combine the unrestricted coefficient calculation with split vanishing
to obtain vanishing on the entire Bessel orbit, not just its definite block. -/
theorem no_split_on_support {A H : ℕ → Type*}
    (W : ∀ j, X → Y → V 0 → H j → ℂ) (coeff : ∀ j, A j → V j →ₗ[ℂ] (H j → ℂ))
    (j : ℕ) (heval : ∀ ξ, ∃ a, ∀ y φ, W (j+1) ξ y φ = coeff (j+1) a (chain L y (j+1) φ))
    {n : ℕ} (hn : 0 < n) (s : Finset ι) (ht : ∀ i ∈ s, T 0 i ^ n = 1)
    (split : ι → Y → Prop)
    (he : ∀ y i, i ∈ s → ∀ k < j+1, ∀ v, L k y (T k i v) = T (k+1) i (L k y v))
    (hfix : ∀ y i, i ∈ s → split i y → ∀ v, T (j+1) i (L j y v) = L j y v)
    {φ : V 0} (hφ : φ ∈ source n (T 0) s) {ξ : X} {y : Y} {r : H (j+1)}
    (hne : W (j+1) ξ y φ r ≠ 0) : ∀ i ∈ s, ¬split i y := by
  intro i hi hsplit
  obtain ⟨a, ha⟩ := heval ξ
  apply hne
  rw [ha, split_vanishing L T hn s i hi (ht i hi) y j (he y i hi)
    (hfix y i hi hsplit) hφ, map_zero]
  rfl

end Support

end Colmez.Seesaw
