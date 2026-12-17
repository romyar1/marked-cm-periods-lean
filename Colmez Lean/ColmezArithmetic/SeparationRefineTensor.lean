import ColmezArithmetic.SeparationSeedPull

/-!
# Analytic frames of tensor products and inverses

Track arbitrary automorphy factors on overlaps. This permits
cancellation of a common multiplier without taking any roots.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I J : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I} {M : LineBundle X J}
    (F : AnalyticFrame p L) (G : AnalyticFrame p M)

def mul : AnalyticFrame p (L.mul M) where
  value z i := F.value z i.1 * G.value z i.2
  nonzero z i hi := mul_ne_zero (F.nonzero z _ (landsIn_inf.mp hi).1)
    (G.nonzero z _ (landsIn_inf.mp hi).2)
  analytic z i hi := (F.analytic z _ (landsIn_inf.mp hi).1).mul
    (G.analytic z _ (landsIn_inf.mp hi).2)
  transition z i j hi hj := by
    change F.value z i.1 * G.value z i.2 *
      (L.transition i.1 j.1 (of ℂ) (p z) * M.transition i.2 j.2 (of ℂ) (p z)) =
      F.value z j.1 * G.value z j.2
    rw [mul_mul_mul_comm,F.transition _ _ _ (landsIn_inf.mp hi).1 (landsIn_inf.mp hj).1,
      G.transition _ _ _ (landsIn_inf.mp hi).2 (landsIn_inf.mp hj).2]

def inv : AnalyticFrame p L.inv where
  value z i := (F.value z i)⁻¹
  nonzero z i hi := inv_ne_zero (F.nonzero z _ hi)
  analytic z i hi := (F.analytic z _ hi).inv (F.nonzero z _ hi)
  transition z i j hi hj := by
    change (F.value z i)⁻¹ * L.transition j i (of ℂ) (p z) = (F.value z j)⁻¹
    have he := F.transition z j i hj hi
    have h₀ := F.nonzero z i hi
    have h₁ := F.nonzero z j hj
    apply mul_left_cancel₀ h₀
    rw [← mul_assoc,mul_inv_cancel₀ h₀,one_mul,← he,mul_right_comm,
      mul_inv_cancel₀ h₁,one_mul]

def Transforms (Λ : Submodule ℤ V) (a : V → V → ℂ) : Prop :=
  ∀ l ∈ Λ, ∀ z i, LandsIn (p z) (L.opens i) → F.value (z + l) i = a l z * F.value z i

namespace Transforms
variable {F G} {Λ : Submodule ℤ V} {a b : V → V → ℂ}

theorem mul (hf : F.Transforms Λ a) (hg : G.Transforms Λ b) :
    (F.mul G).Transforms Λ (fun l z => a l z * b l z) := by
  intro l hl z i hi
  change F.value (z+l) i.1 * G.value (z+l) i.2 = _ * (F.value z i.1 * G.value z i.2)
  rw [hf _ hl _ _ (landsIn_inf.mp hi).1,hg _ hl _ _ (landsIn_inf.mp hi).2,mul_mul_mul_comm]

theorem quotient (hf : F.Transforms Λ a) (hg : G.Transforms Λ b)
    (he : ∀ l ∈ Λ, ∀ z, a l z = b l z) (hn : ∀ l ∈ Λ, ∀ z, b l z ≠ 0) :
    (F.mul G.inv).Transforms Λ (fun _ _ => 1) := by
  intro l hl z i hi
  change F.value (z+l) i.1 * (G.value (z+l) i.2)⁻¹ = 1 * (F.value z i.1 * (G.value z i.2)⁻¹)
  rw [hf _ hl _ _ (landsIn_inf.mp hi).1,hg _ hl _ _ (landsIn_inf.mp hi).2,he l hl z,
    mul_inv, mul_mul_mul_comm,mul_inv_cancel₀ (hn l hl z)]

end Transforms
end Colmez.Vacuum.AnalyticFrame
