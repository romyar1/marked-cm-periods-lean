import ColmezArithmetic.TerminalSource

/-!
# Integral gauges and Hecke translation at the source

The representatives for the dual gauge give integral coordinates.
The other points can use arbitrary integral changes of basis in
the adapted gauge. A Hecke translate is a finite sum, so the
number of terms is immaterial for the ultrametric estimate.
-/
noncomputable section
open New Finset Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {R F H X J : Type} [CommRing R] [NormedField F] [IsUltrametricDist F]
    [AddCommGroup H] [Module R H] {φ : R →+* F}

/-- Coordinates in a gauge need only be linear over the coefficient
ring. Their values are measured after applying the finite embedding. -/
structure Gauge (φ : R →+* F) (H X J : Type) [AddCommGroup H] [Module R H] where
  atPoint : H → X → J → F
  add : ∀ y z x j, atPoint (y + z) x j = atPoint y x j + atPoint z x j
  smul : ∀ r y x j, atPoint (r • y) x j = φ r * atPoint y x j

namespace Gauge

def ball (q : Gauge φ H X J) (hb : ∀ r, ‖φ r‖ ≤ 1) : Submodule R H where
  carrier := {z | ∀ x i, ‖q.atPoint z x i‖ ≤ 1}
  zero_mem' := by
    intro x i
    have h := q.smul 0 0 x i
    simp only [zero_smul, map_zero, zero_mul] at h
    rw [h, norm_zero]
    exact zero_le_one
  add_mem' := by
    intro y z hy hz x i
    rw [q.add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy x i) (hz x i))
  smul_mem' := by
    intro r y hy x i
    rw [q.smul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb r)).trans (hy x i)

variable {I n : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {κ : I → ℕ → ℕ} (q p : Gauge φ H X (WeylIndex n κ)) (hb : ∀ r, ‖φ r‖ ≤ 1)
    (hf : Function.Injective φ) {C : Type} (rep : C → X)
    (hr : ∀ z : q.ball hb, ∀ c i, ∃ r, φ r = q.atPoint z (rep c) i)

def coordinate (hf : Function.Injective φ) (hr : ∀ z : q.ball hb, ∀ c i,
    ∃ r, φ r = q.atPoint z (rep c) i) (k : C × WeylIndex n κ) : q.ball hb →ₗ[R] R where
  toFun z := (hr z k.1 k.2).choose
  map_add' y z := by
    apply hf
    rw [map_add, (hr y k.1 k.2).choose_spec, (hr z k.1 k.2).choose_spec,
      (hr (y + z) k.1 k.2).choose_spec]
    exact q.add y z _ _
  map_smul' r y := by
    apply hf
    change φ (hr (r • y) k.1 k.2).choose = φ (r * (hr y k.1 k.2).choose)
    rw [map_mul, (hr y k.1 k.2).choose_spec, (hr (r • y) k.1 k.2).choose_spec]
    exact q.smul r y _ _

def Transfers (U : Module.End R H) : Prop :=
  ∀ x, ∃ (m : ℕ) (c : Fin m → F) (g : Fin m → I → Matrix n n R) (y : Fin m → X),
    (∀ k, ‖c k‖ ≤ 1) ∧ ∀ z, q.atPoint (U z) x =
      ∑ k, c k • (schur κ (fun i => (g k i).map φ) *ᵥ p.atPoint z (y k))

theorem transfer {U : Module.End R H} (h : q.Transfers p U)
    (z : H) (hz : z ∈ p.ball hb) : U z ∈ q.ball hb := by
  intro x i
  obtain ⟨m, c, g, y, hc, hu⟩ := h x
  rw [hu, Finset.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro k _
  rw [Pi.smul_apply, norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans
  exact
    (Arch.schur_unit_ball φ hb (g k) _ (hz (y k)) i)

def Compared (a : R) (j₀ : n) : Prop :=
  ∀ x, ∃ (c : C) (g : I → Matrix n n R) (u : F), ‖u‖ = 1 ∧ ∀ z,
    p.atPoint z x = u • (schur κ (fun i => (g i).map φ * Arch.inverseLast j₀ (φ a)) *ᵥ
      q.atPoint z (rep c))

theorem test (a : R) (ha : φ a ≠ 0) (j₀ : n) (h : q.Compared p rep a j₀)
    (z : q.ball hb) (hv : ∀ k, a ^ Arch.weight k.2 j₀ ∣ q.coordinate hb rep hf hr k z) :
    (z : H) ∈ p.ball hb := by
  apply Arch.source_classes φ hb a ha j₀ (fun k => q.coordinate hb rep hf hr k z) (p.atPoint z)
    _ hv
  intro x
  obtain ⟨c, g, u, hu, hg⟩ := h x
  refine ⟨c, g, u, hu, ?_⟩
  rw [hg]
  have he : (fun i => φ (q.coordinate hb rep hf hr (c, i) z)) = q.atPoint z (rep c) :=
    funext fun i => (hr z c i).choose_spec
  rw [he]

end Gauge
end Colmez.Terminal
