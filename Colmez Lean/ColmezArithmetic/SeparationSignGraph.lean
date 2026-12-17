import ColmezArithmetic.SeparationSignMetric
import ColmezArithmetic.SeparationRefineProduct

/-!
# Norm cancellation on the trace-one graph
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez.Vacuum.AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I J : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I} {M : LineBundle X J}
    (F : AnalyticFrame p L) {G : AnalyticFrame p M}
    {Λ : Submodule ℤ V} {a b : V → V → ℂ}

def NormLaw (Λ : Submodule ℤ V) (a : V → V → ℂ) : Prop :=
  ∀ l ∈ Λ, ∀ z i, LandsIn (p z) (L.opens i) → ‖F.value (z+l) i‖ = ‖a l z‖ * ‖F.value z i‖

namespace NormLaw
variable {F}

theorem mul (hf : F.NormLaw Λ a) (hg : G.NormLaw Λ b) :
    (F.mul G).NormLaw Λ (fun l z => a l z * b l z) := by
  intro l hl z i hi
  change ‖F.value (z+l) i.1 * G.value (z+l) i.2‖ = _ * ‖F.value z i.1 * G.value z i.2‖
  rw [norm_mul,norm_mul,norm_mul,hf _ hl _ _ (landsIn_inf.mp hi).1,hg _ hl _ _ (landsIn_inf.mp hi).2,
    mul_mul_mul_comm]

theorem pull (hf : F.NormLaw Λ a) (f : X ⟶ X) (d : V →L[ℂ] V)
    (he : ∀ z, p z ≫ f = p (d z)) (hm : ∀ l ∈ Λ, d l ∈ Λ) :
    (F.pull f d he).NormLaw Λ (fun l z => a (d l) (d z)) := by
  intro l hl z j hj
  change ‖F.value (d (z+l)) j‖ = _
  rw [map_add]
  exact hf _ (hm _ hl) _ _ ((pull_inside f d he).mp hj)

theorem quotient (hf : F.NormLaw Λ a) (hg : G.NormLaw Λ b)
    (he : ∀ l ∈ Λ, ∀ z, a l z = b l z) (hn : ∀ l ∈ Λ, ∀ z, b l z ≠ 0) :
    ∀ l ∈ Λ, ∀ z i, LandsIn (p z) ((L.mul M.inv).opens i) →
      ‖(F.mul G.inv).value (z+l) i‖ = ‖(F.mul G.inv).value z i‖ := by
  intro l hl z i hi
  change ‖F.value (z+l) i.1 * (G.value (z+l) i.2)⁻¹‖ = ‖F.value z i.1 * (G.value z i.2)⁻¹‖
  rw [norm_mul,norm_mul,norm_inv,norm_inv,hf _ hl _ _ (landsIn_inf.mp hi).1,
      hg _ hl _ _ (landsIn_inf.mp hi).2,he l hl z,mul_inv,mul_mul_mul_comm,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn l hl z)),one_mul]

end NormLaw

set_option maxHeartbeats 950000 in
theorem metric_quotient (f : X ⟶ X) (d : V →L[ℂ] V) (g h : X ⟶ X)
    (hf : ∀ z, p z ≫ f = p (d z)) (hg : ∀ z, p z ≫ g = p (z + d z))
    (hh : ∀ z, p z ≫ h = p 0) (hd : ∀ l ∈ Λ, d l ∈ Λ) (hF : F.NormLaw Λ a)
    (he : ∀ l ∈ Λ, ∀ z, a (l + d l) (z + d z) = a l z * a l z * a (d l) (d z))
    (hn : ∀ l ∈ Λ, ∀ z, a l z ≠ 0) :
    ∃ G : AnalyticFrame p (((L.pull g).mul ((L.pull h).mul (L.pull h))).mul
        (((L.mul L).mul (L.pull f)).inv)),
      (∀ l ∈ Λ, ∀ z i, LandsIn (p z) ((((L.pull g).mul ((L.pull h).mul (L.pull h))).mul
        (((L.mul L).mul (L.pull f)).inv)).opens i) → ‖G.value (z+l) i‖ = ‖G.value z i‖) ∧
      ∀ z i, G.value z ((i,(i,i)),((i,i),i)) = F.value (z + d z) i *
          (F.value 0 i * F.value 0 i) * (F.value z i * F.value z i * F.value (d z) i)⁻¹ := by
  let c := ContinuousLinearMap.id ℂ V + d
  let Z := F.pull (q := p) h 0 hh
  have hZ : Z.NormLaw Λ (fun _ _ => 1) := by
    intro l _ z i _
    rw [norm_one,one_mul]
    rfl
  have hY := hF.pull f d hf hd
  have hX := hF.pull g c hg (fun l hl => add_mem hl (hd l hl))
  refine ⟨_,(hX.mul (hZ.mul hZ)).quotient ((hF.mul hF).mul hY) ?_ ?_,fun _ _ => rfl⟩
  · intro l hl z
    simp only [mul_one]
    exact he l hl z
  · intro l hl z
    exact mul_ne_zero (mul_ne_zero (hn l hl z) (hn l hl z)) (hn _ (hd l hl) _)

end Colmez.Vacuum.AnalyticFrame
