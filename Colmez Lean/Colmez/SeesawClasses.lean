import Colmez.SeesawCut
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From the invariant tensor to the plain class sum (§6)

Class representatives are used only after taking the sum over the compact
cosets. We work on the product of all integrated quotients, where the
index and the class volume are the corresponding products.
-/

noncomputable section

open Finset MeasureTheory

namespace Colmez.Seesaw

variable {M X C : Type*} [MeasurableSpace X] [Fintype C]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]

/-- An integral constant on each free class is an unweighted sum once the
class index is included. No independent invariance of the summands inside
the integrand is used. -/
theorem integral_class_sum (μ : Measure X) [IsFiniteMeasure μ] (q : X → C)
    (hq : ∀ c, MeasurableSet {x | q x = c}) (index : ℝ)
    (hmass : ∀ c, index * μ.real {x | q x = c} = 1)
    (f : X → M) (g : C → M) (h : ∀ x, f x = g (q x)) :
    index • (∫ x, f x ∂μ) = ∑ c, g c := by
  classical
  let term := fun c ↦ Set.indicator {x | q x = c} (fun _ ↦ g c)
  have he : f = fun x ↦ ∑ c, term c x := by
    funext x
    rw [h, sum_eq_single_of_mem (q x) (mem_univ _)]
    · exact (Set.indicator_of_mem (show x ∈ {y | q y = q x} from rfl) (fun _ ↦ g (q x))).symm
    · intro c _ hc
      exact Set.indicator_of_notMem (show x ∉ {y | q y = c} from Ne.symm hc) _
  have ht (c : C) (_ : c ∈ univ) : Integrable (term c) μ :=
    (integrable_const (g c)).indicator (hq c)
  rw [he, integral_finsetSum _ ht, Finset.smul_sum]
  apply sum_congr rfl
  intro c _
  unfold term
  rw [integral_indicator_const _ (hq c), smul_smul, hmass, one_smul]

/-- The whole finite tensor is fixed by the joint action because that
action permutes the compact cosets. This justifies replacing the integrated
kernel by the plain sum evaluated at an arbitrary section of the class map.
`B` is the type of simultaneous level elements, including the source. -/
theorem joint_class_sum {D B : Type*} [AddCommGroup D] [Module ℂ D] {Y : ℕ → Type*}
    (Ω : ∀ j, Finset (Y j)) (d : (∀ j, Y j) → D) (l : List ℕ) (y₀ : ∀ j, Y j)
    (A : B → Module.End ℂ D) (p : B → ∀ j, Equiv.Perm (Y j))
    (hp : ∀ b j, ∀ t, t ∈ Ω j ↔ p b j t ∈ Ω j)
    (hy : ∀ b j, j ∉ l → p b j (y₀ j) = y₀ j)
    (hd : ∀ b y, A b (d y) = d (fun j ↦ p b j (y j)))
    (μ : Measure X) [IsFiniteMeasure μ] (q : X → C) (rep : C → X)
    (hq : ∀ c, MeasurableSet {x | q x = c}) (index : ℝ)
    (hmass : ∀ c, index * μ.real {x | q x = c} = 1)
    (K : X → D → M) (hequiv : ∀ x, ∃ b, ∀ v, K x v = K (rep (q x)) (A b v)) :
    let full := cutSum Ω d l y₀
    index • (∫ x, K x full ∂μ) = ∑ c, K (rep c) full := by
  intro full
  apply integral_class_sum μ q hq index hmass
  intro x
  obtain ⟨b, hb⟩ := hequiv x
  have hfix : A b full = full := cutSum_invariant Ω d l y₀ (A b) (p b) (hp b) (hy b) (hd b)
  rw [hb, hfix]

end Colmez.Seesaw
