import SharedLean.CM.TracePeriods

/-!
# Complex comparison maps and a trace-dual pair of classes

Use the coordinates of the embeddings on each side. The Betti generator
is the sum of the coordinate vectors. The compatibility with the perfect
pairing is expressed by a scalar of absolute value 2π, allowing either
choice of sign for the alternating pairing.
-/
noncomputable section
open Finset
open scoped Classical Real
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [CharZero E] [Fintype ι]

def generatorPeriod (v : ι → ℂ) : ℂ := ∑ i, v i

def Intertwines (e : ι → E →ₐ[ℚ] ℂ) (C : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) : Prop :=
  ∀ a : E, ∀ v : ι → ℂ, C (fun i => e i a * v i) = fun i => e i a * C v i

structure SplitComparison (e : ι → E →ₐ[ℚ] ℂ) where
  first : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  second : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  left : Intertwines e first
  right : Intertwines e second
  tate : ℂ
  scale : ‖tate‖ = 2 * π
  pair : ∀ v w, (∑ i, first v i * second w i) = tate * ∑ i, v i * w i

variable [DecidableEq ι] {e : ι → E →ₐ[ℚ] ℂ}

omit [Fintype ι] in
theorem Intertwines.support {C : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} (h : Intertwines e C)
    (he : Function.Injective e) (i : ι) (z : ℂ) {j : ι} (hj : j ≠ i) :
    C (Pi.single i z) j = 0 := by
  have hex : ∃ a, e j a ≠ e i a := by
    by_contra! hn
    exact hj (he (AlgHom.ext hn))
  obtain ⟨a,ha⟩ := hex
  have hv : (fun k => e k a * (Pi.single i z : ι → ℂ) k) = e i a • Pi.single i z := by
    funext k
    by_cases hk : k = i
    · subst k
      rfl
    simp [Pi.single_eq_of_ne hk]
  have g := h a (Pi.single i z)
  rw [hv,map_smul] at g
  have g' : e i a * C (Pi.single i z) j = e j a * C (Pi.single i z) j := congrFun g j
  exact (mul_eq_zero.mp (by rw [sub_mul, g', sub_self] :
    (e i a - e j a) * C (Pi.single i z) j = 0)).resolve_left (sub_ne_zero.mpr ha.symm)

theorem Intertwines.period {C : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} (h : Intertwines e C)
    (he : Function.Injective e) (i : ι) (z : ℂ) :
    generatorPeriod (C (Pi.single i z)) = C (Pi.single i z) i :=
  sum_eq_single_of_mem i (mem_univ _) fun _ _ hj => h.support he i z hj

namespace SplitComparison
variable (B : SplitComparison e) (he : Function.Injective e)
include he

theorem period_mul (i : ι) {z : ℂ} (hz : z ≠ 0) :
    generatorPeriod (B.first (Pi.single i z⁻¹)) *
      generatorPeriod (B.second (Pi.single i z)) = B.tate := by
  rw [B.left.period he, B.right.period he]
  have hp := B.pair (Pi.single i z⁻¹) (Pi.single i z)
  rw [sum_eq_single_of_mem i (mem_univ _) (fun _ _ hj => by rw [B.left.support he i _ hj, zero_mul]),
    sum_eq_single_of_mem i (mem_univ _) (fun _ _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]),
    Pi.single_eq_same, Pi.single_eq_same, inv_mul_cancel₀ hz, mul_one] at hp
  exact hp

theorem norm_opposite (i : ι) {z : ℂ} (hz : z ≠ 0) :
    ‖generatorPeriod (B.first (Pi.single i z⁻¹))‖ =
      2 * π / ‖generatorPeriod (B.second (Pi.single i z))‖ := by
  have h := congrArg norm (B.period_mul he i hz)
  rw [norm_mul,B.scale] at h
  exact (eq_div_iff (right_ne_zero_of_mul (h.symm ▸ (by positivity : (2 : ℝ) * π ≠ 0)))).mpr h

end SplitComparison
end SharedLean.CM
