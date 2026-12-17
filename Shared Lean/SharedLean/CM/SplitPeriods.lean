import SharedLean.CM.SplitComparison

/-!
# Completing two systems of Hodge periods to a comparison

Disjoint sets of embedding labels on the two sides allow prescribed
nonzero periods for the two differential spaces. Duality determines
the periods of their opposite classes.
-/
noncomputable section
open Finset
open scoped Classical Real
namespace SharedLean.CM.SplitComparison
variable {E ι J : Type*} [Field E] [CharZero E]

def weightEquiv (d : ι → ℂˣ) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun u i := d i * u i
  invFun v i := (d i)⁻¹ * v i
  left_inv u := by ext1 i; simp
  right_inv v := by ext1 i; simp
  map_add' u v := by ext1 i; simp [mul_add]
  map_smul' a u := by ext1 i; simp [mul_left_comm]

theorem weight_act (e : ι → E →ₐ[ℚ] ℂ) (d : ι → ℂˣ) : Intertwines e (weightEquiv d) := by
  intro a v
  funext i
  exact mul_left_comm (d i : ℂ) _ _

variable [Fintype ι]

def ofWeights (e : ι → E →ₐ[ℚ] ℂ) (d : ι → ℂˣ) (t : ℂˣ) (ht : ‖(t : ℂ)‖ = 2 * π) :
    SplitComparison e where
  first := weightEquiv d
  second := weightEquiv fun i => t / d i
  left := weight_act e _
  right := weight_act e _
  tate := t
  scale := ht
  pair v w := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    change d i * v i * (↑(t / d i) * w i) = _
    rw [Units.val_div_eq_div_val]
    field_simp

variable [DecidableEq ι]

theorem weight_period (d : ι → ℂˣ) (i : ι) (z : ℂ) :
    generatorPeriod (weightEquiv d (Pi.single i z)) = (d i : ℂ) * z := by
  change (∑ j, (d j : ℂ) * (Pi.single i z : ι → ℂ) j) = _
  rw [sum_eq_single_of_mem i (mem_univ _)
    (fun _ _ hj => by rw [Pi.single_eq_of_ne hj,mul_zero]),Pi.single_eq_same]

theorem exists_comparison (e : ι → E →ₐ[ℚ] ℂ)
    (a b : J → ι) (ha : Function.Injective a) (hb : Function.Injective b)
    (hd : ∀ i j, a i ≠ b j) (m n p q : J → ℂ)
    (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    ∃ C : SplitComparison e, C.tate = 2 * (π : ℂ) * Complex.I ∧
      (∀ i, generatorPeriod (C.first (Pi.single (a i) (m i))) = p i) ∧
      ∀ i, generatorPeriod (C.second (Pi.single (b i) (n i))) = q i := by
  let t := Units.mk0 (2 * (π : ℂ) * Complex.I) (by simp [Real.pi_ne_zero])
  have ht : ‖(t : ℂ)‖ = 2 * π := by simp [t,Real.norm_of_nonneg Real.pi_pos.le]
  let u := fun i => Units.mk0 (p i / m i) (div_ne_zero (hp i) (hm i))
  let v := fun i => Units.mk0 ((t : ℂ) * n i / q i)
    (div_ne_zero (mul_ne_zero t.ne_zero (hn i)) (hq i))
  let d := Function.extend a u (Function.extend b v 1)
  refine ⟨ofWeights e d t ht,rfl,fun i => ?_,fun i => ?_⟩
  · change generatorPeriod (weightEquiv d _) = _
    rw [weight_period,show d (a i) = u i from ha.extend_apply _ _ _]
    exact div_mul_cancel₀ _ (hm i)
  · have hi : ¬ ∃ j, a j = b i := fun ⟨j,h⟩ => hd j i h
    have hi' : d (b i) = v i := (Function.extend_apply' _ _ _ hi).trans (hb.extend_apply _ _ _)
    change generatorPeriod (weightEquiv (fun j => t / d j) _) = _
    rw [weight_period,hi',Units.val_div_eq_div_val]
    change (t : ℂ) / ((t : ℂ) * n i / q i) * n i = q i
    have := hn i
    have := hq i
    field_simp

end SharedLean.CM.SplitComparison
