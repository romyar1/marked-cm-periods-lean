import Colmez.RankSource
import Colmez.SeesawCut
import Colmez.SeesawClasses
import Colmez.SeesawPairs
import Colmez.SeesawCoefficients

/-!
# A single nonzero scalar for the arithmetic map

The vector witnessing positive rank comes from the unrestricted Bessel
kernel estimate and the simultaneous source-dimension bound. In particular,
there is no circular use of a rank estimate on the arithmetic map.
-/

noncomputable section

open Module Submodule
open Colmez.TraceKernel
open scoped InnerProductSpace

namespace Colmez.Seesaw

variable {V Y Z ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

/-- The lower composite is nonzero already on the simultaneous trace
kernel, before the comparison scalar is known to be nonzero. -/
theorem lower_nonzero [FiniteDimensional ℂ V]
    {n : ℕ} (hn : 0 < n) (T : ι → Module.End ℂ V) (s : Finset ι) (hT : ∀ i, T i ^ n = 1)
    (hfixed : ∀ i ∈ s, n * finrank ℂ (LinearMap.ker (1 - T i)) ≤ finrank ℂ V)
    (B : V →ₗ[ℂ] Y) (Θ : Y →ₗ[ℂ] Z) (S : Submodule ℂ Y)
    (hB : ∀ x ∈ source n T s, B x ∈ S) (hΘ : Set.InjOn Θ S)
    (b : ℝ) (hb : (finrank ℂ (LinearMap.ker B) : ℝ) ≤ b⁻¹ ^ 12 * finrank ℂ V)
    (hpos : 0 < (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V) :
    ∃ x ∈ source n T s, Θ (B x) ≠ 0 := by
  by_contra! h
  have hle : source n T s ≤ LinearMap.ker B := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact hΘ (hB x hx) S.zero_mem ((h x hx).trans (map_zero _).symm)
  have hd : (n : ℝ) * finrank ℂ V ≤
      n * (finrank ℂ (source n T s) : ℝ) + s.card * (finrank ℂ V : ℝ) := by
    exact_mod_cast dimension T s (fun i _ ↦ hT i) hfixed
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (1 - (s.card : ℝ) / n) * finrank ℂ V ≤ (finrank ℂ (source n T s) : ℝ) := by
    rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hn']
    linarith
  have hdim : (finrank ℂ (source n T s) : ℝ) ≤ finrank ℂ (LinearMap.ker B) :=
    Nat.cast_le.mpr (Submodule.finrank_mono hle)
  rw [sub_mul] at hpos
  linarith

theorem scalar_ne_zero (P : Submodule ℂ V) (L C : V →ₗ[ℂ] Z)
    (hpos : ∃ x ∈ P, L x ≠ 0) {c : ℂ} (h : ∀ x ∈ P, L x = c • C x) : c ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := hpos
  intro hc
  exact hne (by rw [h _ hx, hc, zero_smul])

section Comparison

variable {D J : Type*} [AddCommGroup D] [Module ℂ D]

/-- Pass from the common cut identity to the arithmetic tensor. The
expansion scalar can initially be arbitrary. Its nonvanishing follows
from the positive rank of the lower chain, and only then is invariance
transferred to the glued tensor. -/
theorem compare_glued (P : Submodule ℂ V) (L : V →ₗ[ℂ] Z)
    (eval : D →ₗ[ℂ] V →ₗ[ℂ] Z) (full glued : D) (A : J → Module.End ℂ D)
    (hinv : ∀ j, A j full = full) (hpos : ∃ x ∈ P, L x ≠ 0)
    {c₀ c₁ : ℂ} (hcut : ∀ x ∈ P, L x = c₀ • eval full x)
    (hexp : full = c₁ • glued) :
    c₀ * c₁ ≠ 0 ∧ (∀ j, A j glued = glued) ∧
      ∀ x ∈ P, L x = (c₀ * c₁) • eval glued x := by
  have h (x : V) (hx : x ∈ P) : L x = (c₀ * c₁) • eval glued x := by
    rw [hcut x hx, hexp, map_smul, LinearMap.smul_apply, smul_smul]
  have hc := scalar_ne_zero P L (eval glued) hpos h
  refine ⟨hc, ?_, h⟩
  intro j
  have hj := hinv j
  rw [hexp, map_smul] at hj
  exact smul_right_injective _ (right_ne_zero_of_mul hc) hj

end Comparison

end Colmez.Seesaw
